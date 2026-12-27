import Test262GeneratorMetaCreate

/-!
Evaluate observations in source order, preserving the base of a
reference through parentheses. Ordinary property reads require a
found data slot. Absent entries on a sparse intrinsic are inconclusive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

def strict (a b : V) : Bool :=
  match a,b with
  | .primitive x,.primitive y => Harness.strict x y
  | _,_ => Properties.same a b

def truth : V → Bool
  | .primitive d => d.truth
  | _ => true

def World.neverCtor (h : World) (i : ObjectId) : Option Bool := do
  guard (h.helpers == .ctor)
  let .request m := h.role i | none
  match Constructors.reflectConstructGate .ordinary (.method m.entry) with
  | .invalidNewTarget => return false
  | _ => none

def World.namesOf (h : World) (i : ObjectId) : Option (V × World) := do
  let .instanceProto := h.role i | none
  let o ← h.heap.node i
  guard o.properties.isEmpty
  -- Only the length of the freshly allocated empty array is observable.
  let (j,t) := h.fresh .names {properties := [hidden "length" (num 0) true false]}
  return (.object j,t)

def World.inspect (h : World) (test : Test) (v : V) : Option (V × World) := do
  match test with
  | .kind => return (str (h.typeof v),h)
  | .negate => return (flag (!truth v),h)
  | other =>
    let .object i := v | none
    match other with
    | .prototype => return (← h.parent i,h)
    | .extensible => return (flag (← h.heap.node i).extensible,h)
    | .ownNames => h.namesOf i
    | .ctor => return (flag (← h.neverCtor i),h)
    | _ => none

structure Seen where
  value : V
  receiver : Option ObjectId := none
  deriving Repr

def plain (v : V) (h : World) : Option (Seen × World) := some (⟨v,none⟩,h)

def Term.eval (h : World) (hint : String) : Term → Option (Seen × World)
  | .datum d => plain (.primitive d) h
  | .binding x => do plain (← h.read x) h
  | .functionCtor => plain (.object GeneratorMeta.functionCtor) h
  | .symbol => plain (.symbol h.symbol) {h with symbol := h.symbol+1}
  | .ordinary =>
    let (i,t) := h.ordinary hint
    plain (.object i) t
  | .generator explicitName body =>
    let (i,t) := h.generator (explicitName.getD hint) {body}
    plain (.object i) t
  | .literal item => do
    let (v,t) ← h.literal item
    plain v t
  | .field e k => do
    let (r,t) ← e.eval h ""
    let .object i := r.value | none
    return (⟨← t.data i k,some i⟩,t)
  | .call e args => do
    let (r,t) ← e.eval h ""
    let .object i := r.value | none
    let (v,u) ← t.apply i r.receiver args
    plain v u
  | .construct x args => do
    let .object i ← h.read x | none
    let .generatorCtor := h.role i | none
    let (v,t) ← h.dynamic args
    plain v t
  | .inspect op e => do
    let (r,t) ← e.eval h ""
    let (v,u) ← t.inspect op r.value
    plain v u
  | .has direct e k => do
    let (r,t) ← e.eval h ""
    let .object i := r.value | none
    -- The direct form also requires an unshadowed inherited method.
    if direct then guard ((← t.heap.node i).own (key "hasOwnProperty")).isNone
    plain (flag (← t.has i k)) t
  | .different a b => do
    let (x,t) ← a.eval h ""
    let (y,u) ← b.eval t ""
    plain (flag (!strict x.value y.value)) u
  | .instanceOf a b => do
    let (x,t) ← a.eval h ""
    let (y,u) ← b.eval t ""
    let .object i := y.value | none
    plain (flag (← u.instanceTest x.value i)) u
end JsProof.Test262.GeneratorMeta
