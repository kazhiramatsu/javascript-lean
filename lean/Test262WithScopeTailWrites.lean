import Test262WithScopeTailPause

/-!
The resumed iterations have a stable object and receiver. Conditions may
inspect only the current key. Data reads use a literal or an existing
own property of the unchanged object. Effective writes target existing
writable global cells. Redundant writes to the object are allowed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Context Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
structure Write where
  name : String
  value : V
  deriving Repr

abbrev Writes := List Write

def output : Sink → Option String
  | .initialize x | .store (.name x) => some x
  | _ => none

def Context.right (ctx : Context) : Right → Option V
  | .atom (.literal v) => some v
  | .atom (.name x) => WithScope.Cells.read ctx.cells x
  | _ => none

def Context.write (ctx : Context) (dest : Sink) (rhs : Right) : Option Writes := do
  let x ← output dest
  guard (x != ctx.index)
  let v ← ctx.right rhs
  if let some current := WithScope.Cells.find ctx.cells x then
    guard (decide (current.value = v))
    return []
  guard (!(ctx.source.any fun src => src == x))
  guard (WithScope.Cells.find ctx.globals x).isSome
  return [⟨x,v⟩]

def Context.choose (ctx : Context) (item : String) (test : Condition) : Option Bool := do
  let .name x := test.left | none
  let .literal v := test.right | none
  guard (x == ctx.index)
  return strictEqual (str item) v == test.equal

-- Writes are listed newest first. The loop variable itself is handled
-- separately, since a final observation is never allowed to depend on it.
def Context.emit (ctx : Context) (item : String) : Stmt → Option Writes
  | .skip | .declare _ => some []
  | .seq a b => do
    let u ← ctx.emit item a
    let v ← ctx.emit item b
    return v ++ u
  | .branch test b => do
    if ← ctx.choose item test then ctx.emit item b else return []
  | .put dest rhs => ctx.write dest rhs
  | _ => none

def Context.compile (ctx : Context) : List String → Option Writes
  | [] => some []
  | x::xs => do
    let a ← ctx.emit x ctx.body
    let b ← ctx.compile xs
    return b ++ a

def latest : Writes → String → Option V
  | [],_ => none
  | w::ws,x => if w.name == x then some w.value else latest ws x

def coherent (ws : Writes) : Bool :=
  ws.all fun w => decide (latest ws w.name = some w.value)

-- The normal initial environment is augmented only by the global
-- updates computed above. Hiding the final key gives a partial lookup.
def Plan.lookup (p : Plan) (ws : Writes) (last : Option V) (x : String) : Option V :=
  if p.ctx.index == x then last
  else match latest ws x with
    | some v => some v
    | none => p.cursor.state.field 0 x
end JsProof.Test262.WithScopeTail
