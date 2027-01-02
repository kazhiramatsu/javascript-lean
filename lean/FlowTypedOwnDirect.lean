import FlowTypedArrayVisits

/-! A helper with a direct constructor roster. In addition to the
order and multiplicity of visits, preserve the per-kind obligations
whose arguments include arbitrary heaps or byte stores. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedOwnComposition
open Objects.TypedArrays (Element)
open TypedArrayFamily (Features Family Visits visits_iff)
open TypedArrayVisits (visit visit_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)

def Direct (k : Family) (step : Element → Code Unit Unit) (side : Element → Prop) :=
  (∀ flags : Features, flags.direct = [.passthrough]) ∧
  ∀ half, let kinds := k.elements half
          Trace (visit step kinds) () kinds () ∧ ∀ e ∈ kinds, side e

theorem direct_iff {k : Family} {step : Element → Code Unit Unit}
    {side goal : Element → Prop}
    (one : ∀ e, (Trace (step e) () () () ∧ side e) ↔ goal e) :
    Direct k step side ↔
      (∀ flags : Features, flags.direct = [.passthrough]) ∧
      ∀ half, Visits goal (k.elements half) := by
  refine and_congr Iff.rfl (forall_congr' fun half => ?_)
  constructor
  · rintro ⟨rows,all⟩
    exact visits_iff.mpr fun e m => (one e).mp ⟨(visit_iff.mp rows).2 e m,all e m⟩
  · intro visits
    have get := fun e m => (one e).mpr (visits_iff.mp visits e m)
    exact ⟨visit_iff.mpr ⟨rfl,fun e m => (get e m).1⟩,fun e m => (get e m).2⟩

end JsProof.Test262.TypedOwnComposition
