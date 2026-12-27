import Test262ObjectBoxValues

/-!
Initialize all top-level declarations first. Calls and inspection preserve
left-to-right effects. A short-circuit skips the right operand. The
harness requires an actual Boolean true and compares by SameValue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def last (x : V) : List V → V
  | [] => x
  | y::ys => last y ys

def binary (h : World) (op : Binary) (a b : V) : Option V := do
  match op with
  | .strict => return flag (strict a b)
  | .loose => return flag (← loose h a b)
  | .plus => plus a b
  | .times => times a b
  | .and => return b

def bypass (op : Binary) (a : V) : Bool :=
  match op with | .and => !truth a | _ => false

def view (h : World) (op : View) (v : V) : Option (V × World) := do
  match op with
  | .valueOf => valueOf h v
  | _ => return (← inspect h op v,h)

def evaluate (h : World) : Term → Option (V × World)
  | .literal v => some (v,h)
  | .binding x => do return (← lookup h x,h)
  | .global b => some (.object b.ctor,h)
  | .unboundType x => some (typeof h ((lookup h x).getD .undef),h)
  | .symbol => some (freshSymbol h)
  | .lambda _ v => some (generated h v)
  | .object fields => some (literalObject h fields)
  | .array elements => literalArray h elements
  | .sequence x xs => some (last x xs,h)
  | .construct mode arg _ => do
    let (v,t) ← evaluate h arg
    applyObject t mode v
  | .inspect op arg => do
    let (v,t) ← evaluate h arg
    view t op v
  | .combine op lhs rhs => do
    let (a,t) ← evaluate h lhs
    if bypass op a then return (a,t)
    let (b,u) ← evaluate t rhs
    return (← binary u op a b,u)

def declare (h : World) : Command → Option World
  | .function x v => do
    guard (lookup h x).isNone
    let (fn,t) := generated h v
    return put t x fn
  | .declaration x _ => do
    guard (lookup h x).isNone
    return put h x .undef
  | _ => some h

def instantiate (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do instantiate (← declare h c) cs

def push (h : World) (x : String) (v : V) : Option World := do
  let .object i ← lookup h x | none
  guard (h.extra.arrays.contains i)
  let o ← h.node i
  let (n,true) ← Arrays.lengthOf o | none
  guard (n < Arrays.maxLength)
  let k := Assign.indexKey n
  guard (decide (k.arrayIndex = some n) && (o.own k).isNone)
  let (true,t) := Arrays.writeElement o n true k v | none
  return h.setNode i t

def step (h : World) : Command → Option World
  | .function .. | .declaration _ none => some h
  | .declaration x (some expr) => do
    let (v,t) ← evaluate h expr
    return put t x v
  | .push x v => push h x v
  | .same positive lhs rhs => do
    let (a,t) ← evaluate h lhs
    let (b,u) ← evaluate t rhs
    guard (decide (decide (a = b) = positive))
    return record u (.same positive a b)
  | .assert expr => do
    let (v,t) ← evaluate h expr
    guard (decide (v = flag true))
    return record t (.assertion v)
  | .throws input => do
    let (v,t) ← evaluate h input
    let (.typeError,u) ← convert t .valueOf v | none
    return record u .caught

def execute (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do execute (← step h c) cs

def Program.run (p : Program) : Option World := do
  let h ← instantiate initial p.commands
  execute h p.commands

def Term.relevant : Term → Bool
  | .global .ordinary | .construct .. => true
  | .inspect (.inherits .ordinary) _ | .inspect (.instanceOf .ordinary) _ => true
  | .inspect _ arg => arg.relevant
  | .combine _ a b => a.relevant || b.relevant
  | _ => false

def Command.relevant : Command → Bool
  | .declaration _ (some e) | .assert e => e.relevant
  | .same _ a b => a.relevant || b.relevant
  | .throws _ => true
  | _ => false

def Program.interesting (p : Program) : Bool :=
  p.commands.any Command.observes && p.commands.any Command.relevant

def Program.check (p : Program) : Bool :=
  p.interesting && p.run.isSome
end JsProof.Test262.ObjectBox
