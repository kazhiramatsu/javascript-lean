import Test262CompoundSyntax

/-!
Script instantiation creates fresh, mutable, own var data properties.
Only ResolveBinding, reads and writes of the value are observed in
this fragment. A deferred RHS keeps evaluation, including allocation,
strictly after GetValue and the optional short-circuit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)

def evaluate (h : World) : Operand → Option (V × World)
  | .literal v => some (v,h)
  | .binding x => do return (← ObjectBox.lookup h x,h)
  | .emptyObject => some (ObjectBox.literalObject h [])
  | .symbol _ =>
    -- Keep the reserved well-known identities below 64 disjoint.
    let id := h.extra.symbols
    some (.symbol (64+id),{h with extra := {h.extra with symbols := id+1}})
  | .wrapper b v => do
    guard (decide (ObjectBox.wrapperType v = some b))
    ObjectBox.applyObject h .construct v

def resolve (h : World) (x : String) : Option (Outcome State String) := do
  guard (ObjectBox.lookup h x).isSome
  return (.normal x,h)

def read (h : World) (x : String) : Option (Outcome State (String × V)) := do
  return (.normal (x,← ObjectBox.lookup h x),h)

def rhs (h : World) (arg : Operand) : Option (Outcome State V) := do
  let (v,t) ← evaluate h arg
  return (.normal v,t)

def write (h : World) (x : String) (v : V) : Option (Outcome State Unit) := do
  guard (ObjectBox.lookup h x).isSome
  return (.normal (),put h x v)

def actions (x : String) (arg : Operand) : Actions State String String where
  resolve h := resolve h x
  read := read
  identifier s := some (GeneratorMeta.ascii s)
  rhs h _ := rhs h arg
  apply h op := calculate op h
  write := write

def testNaN (h : World) (x : String) : Option V := do
  let .primitive d ← ObjectBox.lookup h x | none
  return flag (← number d).isNaN

def evaluateExpr (h : World) : Expr → Option (V × World)
  | .operand input => evaluate h input
  | .isNaN x => do return (← testNaN h x,h)
  | .update x op input => do
    let (.normal result,t) ← Objects.Compound.run (actions x input) op h | none
    return (result,t)

def prepare (h : World) (c : Command) : Option World := do
  match c.declares with
  | none => return h
  | some x =>
    if (ObjectBox.lookup h x).isSome then return h
    return put h x .undef

theorem duplicate_var {h : World} {c : Command} {x : String} {v : V}
    (decl : c.declares = some x) (already : ObjectBox.lookup h x = some v) :
    prepare h c = some h := by
  rw [prepare,decl]
  dsimp only
  rw [already]; rfl

def step (h : World) : Command → Option World
  | .declare _ => some h
  | .assign _ x e => do
    guard (ObjectBox.lookup h x).isSome
    let (v,t) ← evaluateExpr h e
    return put t x v
  | .evaluate e => do
    let (_,t) ← evaluateExpr h e
    return t
  | .sameBinding e expected => do
    let (v,t) ← evaluateExpr h e
    guard (decide (ObjectBox.lookup t expected = some v))
    return t
  | .check comp e expected => do
    let (v,t) ← evaluateExpr h e
    guard (comp.test v expected)
    return t

def process (next : World → Command → Option World) (h : World) :
    List Command → Option World
  | [] => some h
  | c::cs => do process next (← next h c) cs

def Program.run (p : Program) : Option World := do
  let start ← process prepare ObjectBox.initial p.commands
  process step start p.commands

def Program.check (p : Program) : Bool :=
  p.commands.any Command.observes && p.commands.any Command.updates && p.run.isSome
end JsProof.Test262.Compound
