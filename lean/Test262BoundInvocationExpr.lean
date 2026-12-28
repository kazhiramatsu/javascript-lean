import Test262BoundInvocationFrame

/-! The expression domain includes primitive literals and equality,
string concatenation, arguments reads and receiver data properties.
All reads are effect-free on these heaps. Logical conjunction tests
the left value and evaluates the right term only when necessary. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open Objects
open DescriptorScripts (Store V strictEq typeofValue boolean)
open Values (Text)

structure Context where
  heap : Store
  self : V
  arguments : ObjectId

def text (s : Text) : V := .primitive (.text s)

def ordinaryThis (v : V) : Option ObjectId := do
  let .object i := v | none
  guard (i != global)
  return i

def evalAtom (c : Context) : Atom → Option V
  | .constant d => some (bindingValue d)
  | .binding x => DescriptorScripts.lookup c.heap x
  | .receiver => some c.self
  | .property s => do
    let i ← ordinaryThis c.self
    read c.heap i (.string s)
  | .tag => do
    let i ← ordinaryThis c.self
    let tag ← read c.heap i Tagging.tagKey
    return Tagging.render (Tagging.builtin false {}) tag
  | .argument n => read c.heap c.arguments (Assign.indexKey n)
  | .count => read c.heap c.arguments Assign.lengthKey
  | .typeOf x => do
    let v ← DescriptorScripts.lookup c.heap x
    return text (Assignments.ascii (typeofValue c.heap v))

def eval (c : Context) : Term → Option V
  | .leaf x => evalAtom c x
  | .append a b => do
    let .primitive (.text s) ← eval c a | none
    let .primitive (.text t) ← eval c b | none
    guard (decide (s.length + t.length ≤ 9007199254740991))
    return text (s ++ t)
  | .equal a b => do return boolean (strictEq (← eval c a) (← eval c b))
  | .both a b => do
    let x ← eval c a
    if Objects.Properties.truthy x then eval c b else return x

variable {c : Context} {a b : Term} {v : V}

theorem and_false (left : eval c a = some v) (no : Objects.Properties.truthy v = false) :
    eval c (.both a b) = some v := by
  rw [eval,left]
  change (if Objects.Properties.truthy v then eval c b else some v) = _
  rw [no];rfl

theorem and_true (left : eval c a = some v) (yes : Objects.Properties.truthy v = true) :
    eval c (.both a b) = eval c b := by
  rw [eval,left]
  change (if Objects.Properties.truthy v then eval c b else some v) = _
  rw [yes];rfl

theorem compare {x y : V} (left : eval c a = some x) (right : eval c b = some y) :
    eval c (.equal a b) = some (boolean (strictEq x y)) := by
  rw [eval,left,right];rfl

theorem concat {s t : Text} (left : eval c a = some (text s)) (right : eval c b = some (text t))
    (fits : s.length + t.length ≤ 9007199254740991) :
    eval c (.append a b) = some (text (s ++ t)) := by
  rw [eval,left,right]
  change ((do guard (decide (s.length + t.length ≤ 9007199254740991));pure (text (s ++ t))) : Option V) = _
  exact DescriptorScripts.guard_then.mpr ⟨decide_eq_true fits,rfl⟩

end JsProof.Test262.BoundInvocation
