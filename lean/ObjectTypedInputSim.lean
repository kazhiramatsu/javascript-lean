import ObjectTypedInputRun

/-!
The ordinary heap and control state may use a width-independent
projection until a script observes the stored bytes. Instantiation only
requires agreement at the internal allocation operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.ObjectInput
open Values

open Static (Frame End Route Phase)
open Assignment.Closing (Hooks)
open ConstructorRealm (Created)
variable {S : Type}

def Compatible (ops : Ops S) (e f : Element) :=
  ∀ (h : Heap S) i n, ops.attach h.extra (record e i n h) =
    ops.attach h.extra (record f i n h)

variable {ops : Ops S} {e f : Element} {i : ObjectId} {h t : Heap S}
  {p q : Frame} {out : End S} {a : Request}

theorem Compatible.step (agree : Compatible ops e f)
    (ok : Step ops e i h p t q) : Step ops f i h p t q := by
  cases p with
  | build r =>
    obtain ⟨size,_,fresh,made,s,write,last,poll⟩ := ok
    exact ⟨size,length _ _ _ _,fresh,made,s,(agree _ _ _).symm.trans write,last,poll⟩
  | _ => exact ok

theorem Compatible.execution (agree : Compatible ops e f)
    (ok : Runs ops e i h p out) : Runs ops f i h p out := by
  induction ok with
  | stop => exact .stop
  | next step _ ih => exact .next (agree.step step) ih

theorem Compatible.construction (agree : Compatible ops e f)
    (ok : Constructs ops e a h out) : Constructs ops f a h out := by
  obtain ⟨j,t,start,run⟩ := ok
  exact ⟨j,t,start,agree.execution run⟩

end JsProof.Objects.TypedArrays.ObjectInput
