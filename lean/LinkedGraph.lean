import LinkedSource
import Certificate

/-!
Link function declarations in a closed, immutable module graph. Calls
and histories use module-qualified names. Import cycles with acyclic
function calls are harmless here because every module body consists
only of imports and hoisted function declarations. The graph's sole
public surface is the first module's exports.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

structure Link where
  owner : String
  aliasName : String
  target : String
  offset : Nat
  deriving Lean.ToExpr, Repr

structure Graph where
  program : Program
  entryPoints : List String
  imports : List Link
  mapping : Option Mapping
  deriving Lean.ToExpr, Repr

def qualify (file name : String) := file ++ "::" ++ name

def resolve (units : List UnitSource) (owner : String) (a : Import) : Result Link := do
  let some fromUnit := units.find? (·.file == a.file)
    | reject "missing-module" (owner ++ " imports " ++ a.file) a.offset
  let target := qualify a.file a.imported
  let some f := lookup fromUnit.declarations a.imported
    | reject "missing-export" target a.offset
  if !f.exported then reject "private-import" target a.offset
  return ⟨owner,a.aliasName,target,a.offset⟩

abbrev Names := List (String × String)

/-- Only the callee of a direct call is a function reference. Binding a
local over a function name is rejected before qualification. This also
prevents a call in a const initializer from bypassing the temporal dead zone. -/
def bindCalls (names : Names) : Nat → Expr → Result Expr
  | 0,_ => reject "parser-limit" "expression too deep to bind"
  | _+1,.lit v => return .lit v
  | _+1,.var x pos => do
    if (names.lookup x).isSome then reject "function-value" x pos
    return .var x pos
  | n+1,.neg arg => return .neg (← bindCalls names n arg)
  | n+1,.bin op x y => return .bin op (← bindCalls names n x) (← bindCalls names n y)
  | n+1,.cond test yes no =>
    return .cond (← bindCalls names n test) (← bindCalls names n yes) (← bindCalls names n no)
  | n+1,.bind x pos init body => do
    if (names.lookup x).isSome then reject "shadowed-call" x pos
    return .bind x pos (← bindCalls names n init) (← bindCalls names n body)
  | n+1,.call x pos args => do
    let some id := names.lookup x | reject "unresolved-call" x pos
    return .call id pos (← args.mapM (bindCalls names n))

def qualifyFunction (file : String) (names : Names) (f : Function) : Result Function := do
  for x in f.params do
    if (names.lookup x).isSome then reject "shadowed-call" (qualify file x) f.offset
  let body ← bindCalls names 256 f.body
  return { f with name := qualify file f.name, body }

def compileUnit (units : List UnitSource) (u : UnitSource) : Result (Program × List Link) := do
  let links ← u.imports.mapM (resolve units u.file)
  let locals := u.declarations.map (fun f => (f.name,qualify u.file f.name))
  let names := locals ++ links.map (fun edge => (edge.aliasName,edge.target))
  return (← u.declarations.mapM (qualifyFunction u.file names),links)

def reachable (units : List UnitSource) : Nat → List String → List String
  | 0,seen => seen
  | n+1,seen =>
    let extra := units.flatMap fun u =>
      if seen.contains u.file then u.imports.map Import.file else []
    let next := (seen ++ extra).eraseDups
    if next.length == seen.length then seen else reachable units n next

def unrestricted (p : Program) (id : String) :=
  match lookup p id with
  | some f =>
    match f.pre with
    | .lit (.boolean true) => true
    | _ => false
  | none => false

def compile (units : List UnitSource) : Result Graph := do
  let entry::dependencies := units | reject "empty-graph" "expected an entry module"
  for u in dependencies do
    if u.mapping.isSome then reject "map-entry-only" u.file
    if entry.mapping.isSome && u.imports.any (fun a => a.file == entry.file) then
      reject "map-reimport" "a dependency cannot invoke the array entry as a scalar"
  let parts ← units.mapM fun u => atModule u.file (compileUnit units u)
  let seen := reachable units units.length [entry.file]
  for u in units do
    if !seen.contains u.file then reject "unused-module" u.file
  let p := parts.flatMap Prod.fst
  if (p.map (·.name)).eraseDups.length != p.length then
    reject "duplicate-binding" "ambiguous function identity"
  checkScope p
  let ids := entry.declarations.filterMap fun f =>
    if f.exported then some (qualify entry.file f.name) else none
  if ids.isEmpty then reject "empty-boundary" "the entry module must export a function"
  for id in ids do
    if !unrestricted p id then reject "open-precondition" id
  let mapping ← match entry.mapping with
    | none => pure none
    | some m => do
      let [a] := entry.imports | reject "unsupported-map" "expected one callback"
      pure (some { m with name := qualify entry.file m.name, target := qualify a.file a.imported })
  return ⟨p,ids,parts.flatMap Prod.snd,mapping⟩

def link (raw : String) : Result Graph := do
  compile (← Reader.read raw)

structure Bound (raw : String) (g : Graph) : Prop where
  source : link raw = .ok g
  nonempty : g.entryPoints ≠ []
  openInputs : g.entryPoints.all (unrestricted g.program) = true

def Verified (raw : String) : Prop :=
  ∃ g, Bound raw g ∧ ∀ f ∈ g.program, Valid g.program f

end JsProof.Linked
