import Lean

/-! Source evidence for ranking. The Python join checks each event against
a confirmed range and the constants in the matched kernel fragment. -/

open Lean Elab Meta

namespace ProofSteps

/-- Opening the definition at arbitrary inputs rules out incidental reductions
such as a subtype projection that happens to return a conjunction at one call. -/
def genericLayout (owner ind : Name) (membership : Bool) : MetaM Bool := do
  let c ← mkConstWithLevelParams owner
  forallTelescopeReducing (← inferType c) fun xs resultType => do
    let value := mkAppN c xs
    if membership then
      unless resultType.isAppOf `Set do return false
      return ← withLocalDeclD `x resultType.appArg! fun x => do
        let prop ← mkAppM ``Membership.mem #[value, x]
        return (← whnf prop).getAppFn.constName? == some ind
    return (← whnf value).getAppFn.constName? == some ind

/-- Keep the named notion whose definition the constructor or eliminator exposes.
For set membership the set former distinguishes e.g. an image from a union. -/
def representation? (ty : Expr) : MetaM (Option (Name × Name)) := do
  let ty := (← instantiateMVars ty).consumeMData
  let some head := ty.getAppFn.constName? | return none
  let env ← getEnv
  let owner ← if head == ``Membership.mem then
      let args := ty.getAppArgs
      pure (args[args.size - 2]?.bind (·.getAppFn.constName?))
    else pure (if env.isProjectionFn head then none else some head)
  let some owner := owner | return none
  let some (.defnInfo _) := env.find? owner | return none
  let some ind := (← whnf ty).getAppFn.constName? | return none
  let some (.inductInfo _) := env.find? ind | return none
  if ind == owner || !(← genericLayout owner ind (head == ``Membership.mem)) then return none
  return some (owner, ind)

def emit (out : IO.FS.Handle) (ci : ContextInfo) (decl : Name) (r : Syntax.Range)
    (kind : String) (step kernelHead : Name) : IO Unit := do
  let a := ci.fileMap.toPosition r.start
  let b := ci.fileMap.toPosition r.stop
  out.putStrLn (toJson (decl.toString, #[a.line,a.column,b.line,b.column],
    kind, step.toString, kernelHead.toString)).compress

structure Written where
  tuples : Std.HashSet Syntax.Range := {}
  unpacked : Std.HashSet Syntax.Range := {}

/-- Record the scrutinee itself. Other terms inside a tactic may have unrelated types. -/
partial def written (s : Syntax) (w : Written := {}) : Written := Id.run do
  let mut w := w
  if s.isOfKind ``Parser.Term.anonymousCtor || s.isOfKind ``Parser.Term.structInst then
    if let some r := s.getRange? then w := { w with tuples := w.tuples.insert r }
  let args := s.getArgs
  if let some kw := args[0]? then
    let atom := kw.getAtomVal
    if atom == "rcases" || atom == "cases" || atom == "obtain" then
      let arg := if atom == "obtain" then args.back? else args[1]?
      if let some arg := arg then
        if let some r := arg.getRange? then w := { w with unpacked := w.unpacked.insert r }
        -- An 'obtain' RHS is wrapped with its ':=' token.
        if atom == "obtain" && arg[0].getAtomVal == ":=" then
          if let some r := arg[1].getRange? then w := { w with unpacked := w.unpacked.insert r }
  for a in args do w := written a w
  return w

initialize
  if let some file ← IO.getEnv "PROOF_MAP_STEPS" then
    let names : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile (file ++ ".names")) >>= fromJson?)
    let wanted := Std.HashSet.ofArray (names.map String.toName)
    let out ← IO.FS.Handle.mk file .write
    Command.addLinter { run := fun cmd => do
      let w := written cmd
      for tree in (← getInfoState).trees do
        tree.visitM' (postNode := fun ci info _ => do
          let some decl := ci.parentDecl? | return
          unless wanted.contains decl do return
          let some r := info.stx.getRange? (canonicalOnly := true) | return
          if info.stx.getHeadInfo matches .original .. then
            if let some (.const _ name, false) := Server.identOf ci info then
              emit out ci decl r "rule" name.toName name.toName
          if let .ofTermInfo ti := info then
            if w.tuples.contains r then
              let some ty := ti.expectedType? | return
              let e := (instantiateMVarsCore ci.mctx ti.expr).1.consumeMData
              let some ctor := e.getAppFn.constName? | return
              let some (.ctorInfo c) := ci.env.find? ctor | return
              if let some (owner, ind) ← ti.runMetaM ci (representation? ty) then
                if ind == c.induct then emit out ci decl r "construct" owner ctor
            else if w.unpacked.contains r then
              let pair ← ti.runMetaM ci do representation? (← inferType ti.expr)
              if let some (owner, ind) := pair then emit out ci decl r "unpack" owner ind
          if let .ofTacticInfo ti := info then
            let kw := ti.stx[0].getAtomVal
            unless ["use", "constructor", "left", "right", "exists"].contains kw do return
            let some g := ti.goalsBefore.head? | return
            let some gd := ti.mctxBefore.findDecl? g | return
            let some val := ti.mctxAfter.getExprAssignmentCore? g | return
            let some ctor := ((instantiateMVarsCore ti.mctxAfter val).1.consumeMData).getAppFn.constName? | return
            let some (.ctorInfo c) := ci.env.find? ctor | return
            if let some (owner, ind) ← ci.runMetaM gd.lctx (representation? gd.type) then
              if c.induct == ind then emit out ci decl r "construct" owner ctor)
      out.flush }

end ProofSteps
