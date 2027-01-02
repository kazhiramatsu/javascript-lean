import JModelTypedDirectRows
import JModelPipeline

/-!
Carry the existential pair of lexer cuts without relaxing the parse.
All three variants must run in both byte orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedDirectFile
open Test262 Objects Objects.TypedArrays
open Test262.TypedArrayDirectWrite
open TypedArrayStates (target targetId)
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open TypedDirectView (Forwarded Resized)
variable {p : TypedArrayDirectWrite.Program}

def Evidence : TypedArrayDirectWrite.Program → Prop
  | .forward f => ∀ le, Forwarded f le
  | .growth g => ∀ le, Resized g le
  | .series q => ∀ le, Validated q.kind 1 ∧ ∃ t, TypedDirectRows.Steps q le q.initial q.rows t

theorem evidence_iff : Evidence p ↔ TypedArrayDirectWrite.Verified p := by
  cases p with
  | forward f => exact forall_congr' fun _ => TypedDirectView.forwarded_iff
  | growth g => exact forall_congr' fun _ => TypedDirectView.resized_iff
  | series q =>
    exact forall_congr' fun _ => and_congr Iff.rfl (exists_congr fun _ => TypedDirectRows.steps_iff)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    TypedArrayDirectWrite.Pass strict src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b)
        TypedArrayDirectWrite.parse strict src Evidence := by
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.TypedDirectFile
