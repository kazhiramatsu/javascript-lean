import Test262ObjectLineageFunctions

/-!
Statement and expression evaluation. Each callback catches only the
specified TypeError, preserving its actual state. A rejected branch
neither succeeds nor throws. Declaration instantiation reserves class
bindings but cannot resolve them until evaluation of the declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def evaluate (h : World) : Term → ResultOf
  | .read v => do
    let (x,t) ← operand h v
    return (.normal x,t)
  | .inspect view v => do
    let (x,t) ← operand h v
    return (.normal (← inspect t view x),t)
  | .get reflect input => do
    let (x,t) ← operand h input
    query t reflect x
  | .contains through receiver input => do
    let (v,t) ← operand h receiver
    guard (through || available t v)
    let (x,u) ← operand t input
    membership u v x
  | .test input target => do
    let (x,t) ← operand h input
    let (f,u) ← operand t target
    instanceOf u x f
  | .create proto props => do
    let (v,t) ← operand h proto
    let (arg,u) ← propertiesArg t props
    create u v arg
  | .invoke kind target args => do
    let (f,t) ← operand h target
    let (xs,u) ← arguments t args
    invoke u kind f xs

def normal (h : World) (e : Term) : Option (V × World) := do
  let (.normal value,t) ← evaluate h e | none
  return (value,t)

def availableName (h : World) (x : String) : Bool :=
  (lookup h x).isNone && !h.extra.classes.contains x

def declare (h : World) : Command → Option World
  | .function x kind => do
    guard (availableName h x)
    let (fn,t) := generated h kind
    return put t x fn
  | .declare x _ => do
    guard (availableName h x)
    return put h x .undef
  | .subclass x => do
    guard (availableName h x)
    return {h with extra := {h.extra with classes := x::h.extra.classes}}
  | _ => some h

def instantiate (h : World) : List Command → Option World
  | [] => some h
  | cmd::cs => do instantiate (← declare h cmd) cs

def replacePrototype (h : World) (x : String) (expr : Term) : Option World := do
  let .object i ← lookup h x | none
  guard (function h i).isSome
  let (v,t) ← normal h expr
  guard (v ≠ .object globalId)
  write t i (key "prototype") v

def Term.catchable : Term → Bool
  | .get .. | .contains true .. | .invoke (.reflect _) .. | .create .. => true
  | _ => false

def step (h : World) : Command → Option World
  | .function .. | .declare _ none => some h
  | .subclass x => do
    guard (h.extra.classes.contains x && (lookup h x).isNone)
    let (fn,t) := generated h .subclass
    return put t x fn
  | .declare x (some expr) | .assign x expr => do
    guard (lookup h x).isSome
    let (v,t) ← normal h expr
    assign t x v
  | .prototype x expr => replacePrototype h x expr
  | .same positive lhs rhs => do
    let (a,t) ← normal h lhs
    let (b,u) ← normal t rhs
    guard (decide (decide (a = b) = positive))
    return record u (.same positive a b)
  | .assert expr => do
    let (v,t) ← normal h expr
    guard (decide (v = flag true))
    return record t (.assertion v)
  | .throws expr => do
    guard expr.catchable
    let (.typeError,u) ← evaluate h expr | none
    return record u .caught

def execute (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do execute (← step h c) cs

def Program.run (p : Program) : Option World := do
  let h ← instantiate initial p.commands
  execute h p.commands

def Command.observes : Command → Bool
  | .same .. | .assert _ | .throws _ => true
  | _ => false

def Term.relevant : Term → Bool
  | .get .. | .contains .. | .test .. | .create .. | .invoke (.reflect _) .. => true
  | .invoke _ ⟨.intrinsic "Object",[]⟩ _ => true
  | _ => false

def Command.relevant : Command → Bool
  | .declare _ (some e) | .assign _ e | .prototype _ e | .throws e | .assert e => e.relevant
  | .same _ a b => a.relevant || b.relevant
  | _ => false

def Program.interesting (p : Program) : Bool :=
  p.commands.any Command.observes && p.commands.any Command.relevant

def Program.check (p : Program) : Bool :=
  p.interesting && p.run.isSome
end JsProof.Test262.ObjectLineage
