import JModelTypedFillActions
import JModelPipeline

/-!
The nonempty reset and observation sequence runs for every selected
mutable factory and every element family, with optional Float16 support.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedFillActionsFile
open Test262 Objects Test262.TypedFillCoerce
open TypedArrayFamily (Family Factory)
open TypedSetOffset (Arg)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedFillActions (Script script_iff)
open TypedArrayFamily (visits_iff)

def Evidence (p : TypedFillCoerce.Program) :=
  p.steps ≠ [] ∧ ∀ flags half, ∀ f ∈ TypedArraySetup.factories .mutable flags,
    ∀ e ∈ p.kind.elements half, Script p.kind e f .none p.steps

theorem evidence_iff {p : TypedFillCoerce.Program} :
    Evidence p ↔ TypedFillCoerce.Passed p := by
  constructor
  · rintro ⟨nonempty,seen⟩
    exact ⟨nonempty,fun flags half f selected => visits_iff.mpr fun e member =>
      script_iff.mp (seen flags half f selected e member)⟩
  · rintro ⟨nonempty,seen⟩
    exact ⟨nonempty,fun flags half f selected e member =>
      script_iff.mpr (visits_iff.mp (seen flags half f selected) e member)⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    TypedFillCoerce.Pass strict src ↔ Accepted sys s TypedFillCoerce.lexAll
      TypedFillCoerce.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.TypedFillActionsFile
