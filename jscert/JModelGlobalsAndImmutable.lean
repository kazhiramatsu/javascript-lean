import JModelGlobalsAndNaN
import FlowGlobalVisibilityFile
import FlowGlobalPrimitiveFile
import FlowGlobalIdentityFile
import FlowClassStringVisitFile
import FlowClassMatcherFile
import FlowTypedImmutableGateFile
import FlowTypedImmutableDescriptorFile
import FlowTypedImmutableDefineFile
import FlowTypedImmutableCreateFile
import FlowTypedImmutableSpeciesFile

/-!
Export exact global name observations, string receiver effects and immutable
array visits. Chunked readers reconstruct the accepted body before execution.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem global_visibility {dynamic : Bool} :
    GlobalVisibility.Pass dynamic mode src ↔
      Accepted sys s GlobalVisibility.lex GlobalVisibility.parse mode src
        (GlobalVisibilityComposition.Runs dynamic mode) := by
  rw [accepted_iff, ← GlobalVisibilityComposition.pass_iff]
  rfl

theorem global_primitive {m : GlobalPrimitive.Mode} :
    GlobalPrimitive.Pass m mode src ↔
      Accepted sys s GlobalPrimitive.lex GlobalPrimitive.parse mode src
        (GlobalPrimitiveComposition.Runs m mode) := by
  rw [accepted_iff, ← GlobalPrimitiveComposition.pass_iff]
  rfl

theorem global_identity {onlyStrict : Bool} :
    GlobalIdentity.Pass onlyStrict mode src ↔
      Accepted sys s GlobalIdentity.lex GlobalIdentity.parse mode src
        (GlobalIdentityComposition.Runs onlyStrict mode) := by
  rw [accepted_iff, ← GlobalIdentityComposition.pass_iff]
  rfl

theorem string_visit :
    StringVisit.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringVisit.parse mode src
        StringVisit.VisitFlow.Complete := by
  rw [← StringVisit.VisitFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_matcher :
    StringMatcher.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringFlagsScan.lexCut a b) StringMatcher.parse mode src
        StringMatcher.MatcherFlow.Complete := by
  rw [← StringMatcher.MatcherFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem typed_immutable_define :
    TypedImmutableDefine.Staged.Pass mode src ↔
      groupedSource sys s TypedImmutableDefine.read TypedImmutableDefine.grouped mode src
        ImmutableDefineFlow.Passed := by
  rw [grouped_source_iff, ← ImmutableDefineFlow.pass_iff]
  rfl

theorem typed_immutable_create :
    TypedImmutableCreate.Staged.Pass mode src ↔
      groupedSource sys s TypedImmutableCreate.read TypedImmutableCreate.grouped mode src
        ImmutableCreateFlow.Passed := by
  rw [grouped_source_iff, ← ImmutableCreateFlow.pass_iff]
  rfl

theorem typed_immutable_gate :
    TypedImmutableGate.Pass mode src ↔
      Accepted sys s TypedImmutableGate.lexAll TypedImmutableGate.parse mode src
        ImmutableTrial.Checked := by
  rw [accepted_iff, ← ImmutableTrial.pass_iff]
  rfl

theorem typed_immutable_descriptor :
    TypedImmutableDescriptor.Pass mode src ↔
      Accepted sys s TypedImmutableDescriptor.lexAll TypedImmutableDescriptor.parse mode src
        ImmutableProbe.Checked := by
  rw [accepted_iff, ← ImmutableProbe.pass_iff]
  rfl

theorem typed_immutable_species :
    TypedImmutableSpecies.Pass mode src ↔
      Accepted sys s TypedImmutableSpecies.lexAll TypedImmutableSpecies.parse mode src
        ImmutableSpeciesFlow.Checked := by
  rw [accepted_iff, ← ImmutableSpeciesFlow.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
