import FlowArrayFromSuccess
import FlowSeries

/-! The observer can have many steps per assertion. If each assertion
preserves the heap, the series checks them all at the exact store on
entry, including in the empty case. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}

theorem inspect_iff {step : A → Code (Heap S) Unit}
    {ok : Heap S → A → Prop} {checks : List A}
    (one : ∀ {x u v}, Runs machine (step x) u () v ↔ ok u x ∧ u = v) :
    Runs machine (Series.compile step checks) h () t ↔ (∀ x ∈ checks, ok h x) ∧ h = t := by
  induction checks with
  | nil =>
    rw [Series.empty]
    exact ⟨fun eq => ⟨fun _ m => (nomatch m),eq⟩,And.right⟩
  | cons x xs ih =>
    rw [Series.cons]
    constructor
    · rintro ⟨mid,head,tail⟩
      obtain ⟨first,rfl⟩ := one.mp head
      obtain ⟨rest,rfl⟩ := ih.mp tail
      refine ⟨fun y m => ?_,rfl⟩
      cases m with
      | head => exact first
      | tail _ m => exact rest y m
    · rintro ⟨all,rfl⟩
      exact ⟨h,one.mpr ⟨all x (.head _),rfl⟩,
        ih.mpr ⟨fun y m => all y (.tail _ m),rfl⟩⟩

end JsProof.Flow.FromPlan
