import JModelFiles
import FlowClassArrayBrandFile
import FlowTypedSpeciesResizeFile
import FlowTypedSpeciesDestinationFile
import FlowBufferBuildFile
import FlowBufferIndexFile
import FlowBufferTargetFile

/-!
Check the brand reached through proxies, the method's requested
length and the actual buffer allocation options.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem buffer_target {empty} :
    BufferTarget.Verified empty mode src ↔
      Accepted sys s BufferTarget.lex BufferTarget.parse mode src
        (fun p => BufferTargetComposition.File p ∧ BufferTarget.emptyArgs p = empty) := by
  rw [accepted_iff,← BufferTargetComposition.verified_iff]
  rfl

theorem array_brand :
    IsArrayScripts.Pass mode src ↔
      Accepted sys s IsArrayScripts.lexAll IsArrayScripts.parse mode src
        (fun ss => ss ≠ [] ∧ IsArrayScripts.BrandFlow.Checked ss) := by
  rw [accepted_iff, ← IsArrayScripts.BrandFlow.pass_iff]
  rfl

theorem typed_species_resize :
    TypedSpeciesResize.Pass mode src ↔
      Accepted sys s TypedSpeciesResize.lexAll TypedSpeciesResize.parse mode src
        TypedSpeciesResizeComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesResizeComposition.pass_iff]
  rfl

theorem typed_species_destination :
    TypedSpeciesDestination.Pass mode src ↔
      Accepted sys s TypedSpeciesDestination.lexAll TypedSpeciesDestination.parse mode src
        TypedSpeciesDestinationComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesDestinationComposition.pass_iff]
  rfl

theorem buffer_build :
    BufferBuild.Pass mode src ↔
      Accepted sys s BufferBuild.lex BufferBuild.parse mode src
        BufferBuildComposition.File := by
  rw [accepted_iff, ← BufferBuildComposition.pass_iff]
  rfl

theorem buffer_index :
    BufferIndex.Pass mode src ↔
      Accepted sys s BufferIndex.lex BufferIndex.parse mode src
        BufferIndexComposition.File := by
  rw [accepted_iff, ← BufferIndexComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
