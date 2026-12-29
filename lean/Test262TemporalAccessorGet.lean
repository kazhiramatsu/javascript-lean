import Test262TemporalAccessorRealm

/-!
Lookup starts on the newly created instance. The inherited getter
receives that instance as its receiver and an empty argument list.
A repeated read for typeof goes through the same dispatch.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

open TemporalBuiltin (ValueSlot)
variable {S : Type} {r : Realm} {s : Site} {w t : World S}
  {i : ObjectId} {v : Payload} {x : Scalar}

def native (s : Site) (w : World S) (j : ObjectId) (_ : List V)
    (h : Heap S) : Option (Outcome S V) := do
  let data ← w.internal j
  let val ← Projection.read data s.field
  return (.normal val.value,h)

def dispatch (r : Realm) (s : Site) (w : World S) : Calls S :=
  fun fn recv args h =>
    if fn = r.getter then
      (enter w.slots (.require s.family) recv args h (native s w)).getD (.typeError,h)
    else (.typeError,h)

structure Obtained (r : Realm) (s : Site) (t : World S) (i : ObjectId) (x : Scalar) : Prop where
  called : enter t.slots (.require s.family) (.object i) [] t.heap (native s t) =
    some (.normal x.value,t.heap)
  inherited : Get (dispatch r s t) t.heap i (key s.field) (.object i) 2 (.normal x.value,t.heap)
  any : ∀ call : Calls S, call r.getter (.object i) [] t.heap = (.normal x.value,t.heap) →
    Get call t.heap i (key s.field) (.object i) 2 (.normal x.value,t.heap)

theorem obtained (live : Live r s t) (made : World.Created w r.proto v i t)
    (family : v.family = s.family) (eq : Projection.read v s.field = some x) :
    Obtained r s t i x := by
  obtain ⟨_,_,node,slot,brand,_,_⟩ := made
  rw [family] at brand node
  have call : enter t.slots (.require s.family) (.object i) [] t.heap (native s t) =
      some (.normal x.value,t.heap) := by
    rw [accepted brand,native,slot]
    dsimp only [Bind.bind,Option.bind]
    rw [eq]
    rfl
  have any : ∀ fn : Calls S, fn r.getter (.object i) [] t.heap = (.normal x.value,t.heap) →
      Get fn t.heap i (key s.field) (.object i) 2 (.normal x.value,t.heap) := by
    intro fn hit
    obtain ⟨_,parent,own⟩ := live.field
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← hit]
    exact Objects.Read.getter
  refine ⟨call,any _ ?_,any⟩
  rw [dispatch,ite_eq_left rfl,call]
  rfl

theorem wrong_family (w : World S) (s : Site) (v : Payload) (r : Realm)
    (made : World.Created w r.proto v i t) (bad : s.family ≠ v.family) :
    enter t.slots (.require s.family) (.object i) [] t.heap (native s t) =
      some (.typeError,t.heap) := by
  apply rejected
  exact made.2.2.2.2.2.1 _ bad

def Repeated (r : Realm) (s : Site) (t : World S) (i : ObjectId) (a : Row) :=
  ∀ label, a.typeTest = some label → a.binding.isSome = true ∧
    Obtained r s t i a.expected ∧
    IntrinsicType.typeOf r.calls a.expected.value = .primitive (.text label)

theorem repeated {a : Row} (kind : typeOK a = true) (got : Obtained r s t i a.expected) :
    Repeated r s t i a := by
  intro label present
  rw [typeOK,present] at kind
  obtain ⟨bound,tag⟩ := Bool.and_eq_true_iff.mp kind
  refine ⟨bound,got,?_⟩
  rw [of_decide_eq_true tag,type_name]
  cases a.expected <;> rfl

end JsProof.Test262.TemporalAccessor
