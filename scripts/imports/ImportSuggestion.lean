import Lean.Elab.Frontend
import Lean.Meta.Hint

open Lean Language Elab

/-! Extract the structured edit behind ImportGraph's `Modify imports` quick fix. -/

private partial def importEdit? : MessageData → Option (Lsp.Range × String)
  | .ofWidget widget _ => do
    guard (widget.id == ``Lean.Meta.Hint.tryThisDiffWidget ||
      widget.id == ``Lean.Meta.Hint.textInsertionWidget)
    let props := widget.props.run' {}
    return (← (props.getObjValAs? Lsp.Range "range").toOption,
      ← (props.getObjValAs? String "suggestion").toOption)
  | .withContext _ msg | .withNamingContext _ msg | .nest _ msg | .group msg
    | .tagged _ msg => importEdit? msg
  | .compose a b => importEdit? a <|> importEdit? b
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [fileName, setupFile, outputFile, offset] := args
    | throw <| IO.userError "expected a source path, module setup, output path and offset"
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile fileName) fileName
  let setup ← ModuleSetup.load setupFile
  let opts := setup.options.toOptions
  unsafe enableInitializersExecution
  let initial ← (Language.Lean.process (fun header => pure <| .ok {
    mainModuleName := setup.name
    package? := setup.package?
    isModule := header.isModule
    imports := header.imports
    opts := opts
  }) none).run { inputCtx with }
  let tree := Language.toSnapshotTree initial
  if ← tree.runAndReport opts then
    return 1
  let commandPos := inputCtx.fileMap.toPosition ⟨offset.toNat!⟩
  let edit? := tree.getAll.findSome? fun snapshot =>
    snapshot.diagnostics.msgLog.toList.findSome? fun msg =>
      if msg.pos == commandPos then importEdit? msg.data else none
  let output := edit?.map fun (range, text) =>
    let range := inputCtx.fileMap.lspRangeToUtf8Range range
    Json.mkObj [("start", toJson range.start.byteIdx), ("end", toJson range.stop.byteIdx),
      ("text", toJson text)]
  IO.FS.writeFile outputFile (toJson output).compress
  return 0
