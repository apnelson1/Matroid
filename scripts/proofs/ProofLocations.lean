import ProofTerms
import ProofSteps

/-! Loaded into Lean as a linter during a read-only replay of each source file. -/

open Lean Elab ProofScan

namespace ProofLocations

structure Targets where
  anchors : Std.HashSet String
  refineKeys : Std.HashSet String

abbrev Requests := Std.HashMap Name Targets

/-- Restrict highlights to complete syntax in the parsed command. A macro may
attach a generated tactic to just a keyword or a rewrite rule. -/
structure Written where
  expressions : Std.HashSet Syntax.Range := {}
  tactics : Std.HashSet Syntax.Range := {}

partial def writtenRanges (termKinds tacticKinds : Parser.SyntaxNodeKindSet) (stx : Syntax)
    (acc : Written := {}) : Written := Id.run do
  let mut acc := acc
  let k := stx.getKind
  if let some r := stx.getRange? (canonicalOnly := true) then
    if termKinds.contains k && k != ``Parser.Term.byTactic then
      acc := { acc with expressions := acc.expressions.insert r }
    if tacticKinds.contains k || k == ``Parser.Tactic.tacticSeq ||
        k == ``Parser.Tactic.tacticSeq1Indented || k == ``Parser.Tactic.tacticSeqBracketed then
      acc := { acc with tactics := acc.tactics.insert r }
  for child in stx.getArgs do
    acc := writtenRanges termKinds tacticKinds child acc
  return acc

def emit (ranges : Std.HashSet Syntax.Range) (targets : Targets) (out : IO.FS.Handle) (ci : ContextInfo) (name : Name) (stx : Syntax)
    (kind : String) (e : Expr) (lctx : LocalContext) (mctx : MetavarContext) : IO Unit := do
  let some r := stx.getRange? (canonicalOnly := true) | return
  if !ranges.contains r || r.start >= r.stop then return
  let e := (instantiateMVarsCore mctx e).1.consumeMData
  if kind == "expression" && !e.isApp then return
  let vars := lctx.getFVars
  let names := lctx.foldl (fun acc d => d.userName.toString :: acc) []
  let closed := e.abstract vars
  let (root, st) := (walk ci.env closed 0 names).run { sourcePass := true, refineKeys := targets.refineKeys }
  let keys := if kind == "expression" then Id.run do
      let some s := root | return #[]
      if !targets.anchors.contains s.anchor then return #[]
      return #[locationKey targets.refineKeys s closed names]
    else st.shapes.toArray.map (·.1.2)
  let keys := keys.filter fun k => targets.anchors.contains k.1
  if keys.isEmpty then return
  let a := ci.fileMap.toPosition r.start
  let b := ci.fileMap.toPosition r.stop
  out.putStrLn (toJson (name.toString, kind, #[a.line,a.column,b.line,b.column], keys)).compress

partial def collect (written : Written) (targets : Requests) (out : IO.FS.Handle) (t : InfoTree) (ctx : Option ContextInfo := none)
    (inBody : Bool := false) : IO Unit := do
  match t with
  | .context c child => collect written targets out child (c.mergeIntoOuter? ctx) inBody
  | .node info children =>
    let some ci := ctx | return
    let inBody := inBody || (match info with
      | .ofCustomInfo c => c.value.typeName == ``Term.BodyInfo
      | _ => false)
    if inBody then
      if let some (name, keys) := ci.parentDecl?.bind (fun n => targets[n]?.map (n, ·)) then
        match info with
        | .ofTermInfo ti =>
          unless ti.isBinder || ti.stx.isOfKind ``Parser.Term.byTactic do
            emit written.expressions keys out ci name ti.stx "expression" ti.expr ti.lctx ci.mctx
        | .ofTacticInfo ti =>
          for g in ti.goalsBefore do
            if ti.mctxBefore.getExprAssignmentCore? g |>.isSome then continue
            let some v := ti.mctxAfter.getExprAssignmentCore? g | continue
            let some decl := ti.mctxBefore.findDecl? g | continue
            emit written.tactics keys out ci name ti.stx "tactic" v decl.lctx ti.mctxAfter
        | _ => pure ()
    for child in children do collect written targets out child (info.updateContext? ctx) inBody
  | .hole _ => pure ()

initialize
  if let some file ← IO.getEnv "PROOF_MAP_SPANS" then
    let request ← IO.FS.readFile (file ++ ".targets")
    let rows : Array (String × List (String × Bool)) ← IO.ofExcept (Json.parse request >>= fromJson?)
    let targets : Requests := .ofList <| rows.toList.map fun (n, keys) =>
      (n.toName, ⟨.ofList (keys.map Prod.fst), .ofList ((keys.filter Prod.snd).map Prod.fst)⟩)
    let out ← IO.FS.Handle.mk file .write
    Command.addLinter { run := fun cmd => do
      let env ← getEnv
      let kinds := fun cat => ((Parser.getParserCategory? env cat).getD default).kinds
      let written := writtenRanges (kinds `term) (kinds `tactic) cmd
      for tree in (← getInfoState).trees do collect written targets out tree
      out.flush }

end ProofLocations
