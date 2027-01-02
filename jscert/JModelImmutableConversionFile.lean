import JModelImmutableConversionMove
import JModelImmutableConversionSlice
import JModelSpelled

/-!
Use the source-spelling route for conversion tables. The candidate is
only admissible when its complete rendering matches the original body.
Each row and each ordered pair is tied to that same candidate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableConversionFile
open Test262 Test262.BufferConversions Objects Objects.Buffers Objects.Buffers.Lock
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open ImmutableMachine (action ask query)

def Evidence (p : BufferConversions.Program) :=
  Within p ∧ match p.family with
    | .transfer => ImmutableConversionMove.Table p.rows
    | .slice => ImmutableConversionSlice.Table p.rows

theorem evidence_iff {p : BufferConversions.Program} :
    Evidence p ↔ BufferConversions.Runs p := by
  rw [Evidence,BufferConversions.Runs]
  refine and_congr Iff.rfl ?_
  cases p.family with
  | transfer => exact ImmutableConversionMove.table_iff
  | slice => exact ImmutableConversionSlice.table_iff

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    BufferConversions.Pass strict src ↔
      ∃ p, Accepted sys s (fun text => .ok text) (Files.spelled BufferConversions.render p)
        strict src Evidence := by
  constructor
  · rintro ⟨h,p,text,comment,run⟩
    exact ⟨p,Files.spelling_iff.mpr ⟨⟨h,comment,text⟩,evidence_iff.mpr run⟩⟩
  · rintro ⟨p,proof⟩
    obtain ⟨⟨h,comment,text⟩,run⟩ := Files.spelling_iff.mp proof
    exact ⟨h,p,text,comment,evidence_iff.mp run⟩

end JsProof.JSCert.Registered.ImmutableConversionFile
