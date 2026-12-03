import Lean

/-! Read kernel theorem values from the modules selected by the Python driver.
The explicit application tree is a structural comparison. Only the separate
kernel check certifies that a named theorem inhabits another theorem's type. -/

open Lean

namespace ProofScan

structure SourceModule where
  moduleName : String
  declarations : Array String
  deriving FromJson

/-- Binder names and implicit arguments are omitted. Bound variables are
de Bruijn indices. A missing shape propagates upwards, so a truncated term
cannot accidentally equal a complete fragment. -/
structure Shape where
  text : String
  size : Nat
  rules : Array String
  -- Names connect a fragment to the same declaration during source replay.
  anchor : String
  deriving Inhabited

/-- The second component distinguishes colliding explicit trees using their full applications. -/
abbrev LocationKey := String × Option String

structure ScanState where
  refineKeys : Std.HashSet String := {}
  sourcePass : Bool := false
  examples : Std.HashMap String (Expr × Array String) := {}
  visits : Nat := 0
  limited : Bool := false
  shapes : Std.HashMap (String × LocationKey) (Nat × List String × Nat) := {}
  deriving Inhabited

abbrev ScanM := StateM ScanState

def atom (s : String) : Shape := ⟨s, 1, #[], s⟩

def node (head : String) (children : Array (Option Shape)) (rules : Array String := #[]) : Option Shape := do
  let args ← children.mapM id
  let size := args.foldl (fun n a => n + a.size) 1
  guard (size ≤ 36)
  return ⟨"(" ++ String.intercalate " " (head :: (args.map (·.text)).toList) ++ ")",
    size, args.foldl (fun acc a => acc ++ a.rules) rules,
    "(" ++ String.intercalate " " (head :: (args.map Shape.anchor).toList) ++ ")"⟩

def proofHead (env : Environment) : Option ConstantInfo → Bool
  | some (.thmInfo _) => true
  | some (.ctorInfo c) =>
    (env.find? c.induct).any fun ind => ind.type.getForallBody.isProp
  | _ => false

/-- Count nearer binders of the same name. Extra section variables outside
this binder do not change the reference, and shadowed binders remain distinct. -/
def binderRef (locals : List String) (i : Nat) : Option String := do
  let name ← locals[i]?
  return "v" ++ (toJson (name, (locals.take i).count name)).compress

/-- Only needed for a colliding location key. Retain implicit arguments and
binder domains. Bound indices inside the expression are intrinsically local.
An incomplete or oversized comparison supplies no disambiguating evidence. -/
partial def fullTree (e : Expr) (locals : List String) (depth : Nat) : StateT Nat Option Json := do
  let fuel ← get
  guard (fuel > 0)
  set (fuel - 1)
  let child := fun e => fullTree e locals depth
  let under := fun e => fullTree e locals (depth+1)
  match e with
  | .bvar i =>
    if i < depth then return toJson ("bound", i)
    let some ref := binderRef locals (i-depth) | failure
    return toJson ref
  | .const n _ => return toJson ("const", n.toString)
  | .sort _ => return toJson "sort"
  | .lit v => return toJson ("lit", reprStr v)
  | .mdata _ b => child b
  | .app f a => return Json.arr #[toJson "app", ← child f, ← child a]
  | .lam _ t b _ => return Json.arr #[toJson "lam", ← child t, ← under b]
  | .forallE _ t b _ => return Json.arr #[toJson "forall", ← child t, ← under b]
  | .letE _ t v b _ => return Json.arr #[toJson "let", ← child t, ← child v, ← under b]
  | .proj n i b => return Json.arr #[toJson "proj", toJson n.toString, toJson i, ← child b]
  | .fvar .. | .mvar .. => failure

def locationKey (refineKeys : Std.HashSet String) (s : Shape) (e : Expr)
    (locals : List String) : LocationKey :=
  (s.anchor, if refineKeys.contains s.anchor then
    ((fullTree e locals 0).run' 1024).map Json.compress else none)

partial def walk (env : Environment) (e : Expr) (depth : Nat) (locals : List String) (binders : List Expr := []) : ScanM (Option Shape) := do
  if depth > 150 || (← get).visits ≥ 12000 then
    modify fun st => { st with limited := true }
    return none
  modify fun st => { st with visits := st.visits + 1 }
  match e with
  | .bvar i =>
    let some anchor := binderRef locals i | return none
    return some { atom s!"#{i}" with anchor }
  | .const n _ => return some (atom n.toString)
  | .lit v => return some (atom (reprStr v))
  | .mdata _ b => walk env b depth locals binders
  | .lam n _ b _ => return node "λ" #[← walk env b (depth+1) (n.toString :: locals) (e :: binders)]
  | .letE n _ v b _ => return node "let" #[← walk env v (depth+1) locals binders, ← walk env b (depth+1) (n.toString :: locals) (e :: binders)]
  | .proj n i b => return node s!"{n}.proj{i}" #[← walk env b (depth+1) locals binders]
  | .app .. =>
    let f := e.getAppFn
    let info := f.constName?.bind env.find?
    let mut ty := info.map (·.type)
    let mut children := #[]
    if !f.isConst then children := children.push (← walk env f (depth+1) locals binders)
    for a in e.getAppArgs do
      match ty with
      | some (.forallE _ _ b bi) =>
        ty := some b
        if bi.isExplicit then children := children.push (← walk env a (depth+1) locals binders)
      | _ =>
        ty := none
        children := children.push (← walk env a (depth+1) locals binders)
    let proof := proofHead env info
    let result := node (f.constName?.map Name.toString |>.getD "@") children (if proof then #[f.constName!.toString] else #[])
    if proof || (← get).sourcePass then
      if let some s := result then
        if s.size ≥ 4 && (s.rules.size ≥ 2 || (← get).sourcePass) then
          modify fun st =>
            let key := (s.text, locationKey st.refineKeys s e locals)
            let count := st.shapes[key]?.map (·.2.2) |>.getD 0
            let examples := if st.sourcePass || st.examples.contains s.text then st.examples else
              let closed := binders.foldl (init := e) fun b outer =>
                match outer with
                | .lam n t _ bi => mkLambda n bi t b
                | .letE n t v _ nd => mkLet n t v b nd
                | _ => b
              st.examples.insert s.text (closed, s.rules)
            { st with shapes := st.shapes.insert key (s.size, locals, count + 1), examples }
    return result
  | _ => return none

/-- Drop theorem telescope lambdas. References inside the body retain their
binding positions. A lambda introduced inside a fragment remains in its key. -/
def body (e : Expr) (binders : List Expr) : Expr × List Expr :=
  match e with
  | .lam _ _ b _ => body b (e :: binders)
  | .mdata _ b => body b binders
  | _ => (e, binders)

def scanBody (env : Environment) (e : Expr) (binders : List Expr) : ScanState := Id.run do
  let locals := binders.map fun b => b.bindingName!.toString
  let first := ((walk env e 0 locals binders).run {}).2
  let mut seen : Std.HashSet String := {}
  let mut collisions : Std.HashSet String := {}
  for ((_, (anchor, _)), _) in first.shapes.toArray do
    if seen.contains anchor then collisions := collisions.insert anchor
    seen := seen.insert anchor
  if collisions.isEmpty then return first
  return ((walk env e 0 locals binders).run { refineKeys := collisions }).2

/-- Candidate proof and type in the universe context of the source theorem. -/
structure Adapter where
  kind : String
  type : Expr
  proof : Expr
  deriving Inhabited

/-- Preserve the input telescope. At the conclusion, project either conjunct,
possibly underneath an existential while retaining the very same witness. -/
partial def projections (type proof : Expr) : Array Adapter := Id.run do
  let type := type.consumeMData
  if let .forallE n dom tail bi := type then
    let under := mkApp (proof.liftLooseBVars 0 1) (.bvar 0)
    return (projections tail under).map fun a =>
      { a with type := mkForall n bi dom a.type, proof := mkLambda n bi dom a.proof }
  if let some (left, right) := type.app2? ``And then
    return #[⟨"And.left", left, mkApp3 (mkConst ``And.left) left right proof⟩,
             ⟨"And.right", right, mkApp3 (mkConst ``And.right) left right proof⟩]
  if let some (dom, pred) := type.app2? ``Exists then
    let .lam n _ conjunction bi := pred | return #[]
    let some (left, right) := conjunction.app2? ``And | return #[]
    let levels := type.getAppFn.constLevels!
    let adapt (proj : Name) (side : Expr) : Adapter := Id.run do
      let q := mkLambda n bi dom side
      let step := mkApp3 (mkConst proj) (left.liftLooseBVars 0 1)
        (right.liftLooseBVars 0 1) (.bvar 0)
      let f := mkLambda n .default dom (mkLambda `h .default conjunction step)
      return ⟨s!"Exists.imp {proj}", mkApp2 (mkConst ``Exists levels) dom q,
        mkAppN (mkConst ``Exists.imp levels) #[dom, pred, q, f, proof]⟩
    return #[adapt ``And.left left, adapt ``And.right right]
  return #[]

def typeKey (type : Expr) (params : List Name) : UInt64 :=
  let us := params.zipIdx.map fun (_, i) => Level.param (.num .anonymous i)
  hash (type.instantiateLevelParams params us)

def checked (env : Environment) (source target : TheoremVal) (a : Adapter) : Bool :=
  let value := a.proof.instantiateLevelParams source.levelParams
    (target.levelParams.map Level.param)
  let probe := Declaration.thmDecl { target with name := `_proofScanCheck, value }
  (env.toKernelEnv.addDecl {} probe).isOk

/-- One instantiated proposition per shape in this declaration. Open the binders
around the actual kernel subterm before inferring its type. -/
def describe (env : Environment) (examples : Std.HashMap String (Expr × Array String)) : IO (Array (String × Array String × Option String)) := do
  let describeAll : MetaM _ := do
    let mut rows := #[]
    for (shape, (closed, rules)) in examples.toArray do
      let label? ← try
        let label ← Meta.lambdaLetTelescope closed fun _ fragment => do
          let type ← Meta.inferType fragment
          return (← Meta.ppExpr type).pretty 100
        pure (some label)
      catch _ => pure none
      rows := rows.push (shape, rules, label?)
    return rows
  let opts := pp.maxSteps.set {} 500
  return (← describeAll.toIO { fileName := "<proof map>", fileMap := default, options := opts }
    { env }).1

def scan (mods : Array SourceModule) : IO Unit := do
  let imports := mods.map fun m => { module := m.moduleName.toName, importAll := true : Import }
  -- Load notation and delaborators for the propositions shown in the map.
  let env ← importModules (loadExts := true) (leakEnv := true) imports {}
  let mut types : Std.HashMap UInt64 (Array (String × TheoremVal)) := {}
  let mut theorems : Array (String × TheoremVal) := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m.moduleName.toName | continue
    let wanted := Std.HashSet.ofList (m.declarations.toList.map String.toName)
    -- A combined import can resolve a name to another module's proof of the same type.
    for decl in env.header.moduleData[idx]!.constants do
      let .thmInfo t := decl | continue
      unless wanted.contains t.name do continue
      if t.value.hasSorry then continue
      let key := typeKey t.type t.levelParams
      types := types.insert key ((types[key]?.getD #[]).push (m.moduleName, t))
      theorems := theorems.push (m.moduleName, t)
  let out ← IO.getStdout
  for (modName, t) in theorems do
    let (e, binders) := body t.value []
    let st := scanBody env e binders
    let ref := mkConst t.name (t.levelParams.map Level.param)
    let mut uses := #[]
    let adapters := (projections t.type ref).push ⟨"direct", t.type, ref⟩
    for a in adapters do
      for (targetModule, target) in types[typeKey a.type t.levelParams]?.getD #[] do
        if t.name != target.name && (a.kind != "direct" || Name.quickLt t.name target.name)
            && checked env t target a then
          let reference :=
            if t.value.getUsedConstants.contains target.name then "source calls target"
            else if target.value.getUsedConstants.contains t.name then "target calls source"
            else "no direct proof reference"
          uses := uses.push (Json.arr #[toJson targetModule, toJson target.name.toString, toJson a.kind, toJson reference])
    out.putStrLn (Json.mkObj [("module", toJson modName), ("name", toJson t.name.toString),
      ("shapes", toJson st.shapes.toArray), ("examples", toJson (← describe env st.examples)), ("uses", toJson uses),
      ("bounded", toJson st.limited) ]).compress
  for m in mods do
    out.putStrLn (Json.compress (toJson m.moduleName))

end ProofScan

unsafe def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected module-list JSON path")
  let mods ← IO.ofExcept (Json.parse (← IO.FS.readFile input) >>= fromJson?)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  ProofScan.scan mods
