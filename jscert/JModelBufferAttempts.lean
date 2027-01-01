import JModelFiles
import FlowTypedSpeciesRegionArgsFile
import FlowTypedSpeciesCountFile
import FlowTypedSpeciesIdentityFile
import FlowBufferAttemptFile
import FlowBufferSpeciesFile

/-!
Follow reentrant allocation requests, the resulting byte copy and
the exact species argument list. A host limit is a separate diagnostic.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem buffer_attempt {withHelper} :
    BufferAttempt.Verified withHelper mode src ↔
      Accepted sys s BufferAttempt.lex BufferAttempt.parse mode src
        (fun p => BufferAttemptComposition.File p ∧ (p.detachments != 0) = withHelper) := by
  rw [accepted_iff,← BufferAttemptComposition.verified_iff]
  rfl

theorem buffer_species :
    BufferSpecies.Pass mode src ↔
      Accepted sys s BufferSpecies.lex BufferSpecies.parse mode src
        BufferSpeciesComposition.File := by
  rw [accepted_iff, ← BufferSpeciesComposition.pass_iff]
  rfl

theorem typed_species_region_args :
    TypedSpeciesRegionArgs.Pass mode src ↔
      Accepted sys s TypedSpeciesRegionArgs.lexAll TypedSpeciesRegionArgs.parse mode src
        TypedSpeciesRegionArgsComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesRegionArgsComposition.pass_iff]
  rfl

theorem typed_species_count :
    TypedSpeciesCount.Pass mode src ↔
      Accepted sys s TypedSpeciesCount.lexAll TypedSpeciesCount.parse mode src
        TypedSpeciesCountComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesCountComposition.pass_iff]
  rfl

theorem typed_species_identity :
    TypedSpeciesIdentity.Pass mode src ↔
      Accepted sys s TypedSpeciesIdentity.lexAll TypedSpeciesIdentity.parse mode src
        TypedSpeciesIdentityComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesIdentityComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
