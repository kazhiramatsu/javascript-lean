import FlowTypedArrayVisitsChecks

/-! A deterministic helper traversal and per-visit obligations, for
example a universal quantification over physical byte representations. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedTransferPlans
open Flow.Linear (Code)
open DataViewFlow (Trace)
open TypedArrayFamily (Factory Visits)
open Objects.TypedArrays (Element)
open TypedArrayVisits (table expected all_steps)

def Direct (step : Factory → Element → Code Unit Unit)
    (side : Factory → Element → Prop) (kinds : List Element) (fs : List Factory) :=
  Trace (table step kinds fs) () (expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, side f e

theorem direct_iff {step : Factory → Element → Code Unit Unit}
    {side ok : Factory → Element → Prop} {kinds : List Element} {fs : List Factory}
    (one : ∀ f e, (Trace (step f e) () () () ∧ side f e) ↔ ok f e) :
    Direct step side kinds fs ↔ ∀ f ∈ fs, Visits (ok f) kinds := by
  rw [Direct,all_steps]
  constructor
  · rintro ⟨runs,need⟩ f m
    exact TypedArrayFamily.visits_iff.mpr fun e j => (one f e).mp ⟨runs f m e j,need f m e j⟩
  · intro all
    have hit := fun f m e j => (one f e).mpr (TypedArrayFamily.visits_iff.mp (all f m) e j)
    exact ⟨fun f m e j => (hit f m e j).1,fun f m e j => (hit f m e j).2⟩

end JsProof.Test262.TypedTransferPlans
