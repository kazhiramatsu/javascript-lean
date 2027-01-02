import JModelFiles
import FlowKeyedEachFile
import FlowKeyedIteratorFile
import FlowKeyedResumeFile
import FlowKeyedResumeMetadata
import FlowClassRegExpFlagsFile
import FlowClassRegExpFlagRealmFile
import FlowClassStringBuildFile
import FlowTypedCtorBackedFile
import FlowTypedCtorSubclassFile
import FlowTypedStaticGateFile

/-!
Iterator progress, live collection state and the terminal completion
remain visible at each file boundary. The complete script observes
flag lookup, realm provenance, string assembly and typed constructors.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem regexp_flags :
    RegexpFlags.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringFlagsScan.lexCut a b) RegexpFlags.parse mode src
        RegexpFlags.AggregateFlow.Complete := by
  rw [← RegexpFlags.AggregateFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_flag_realm :
    RegexpFlagRealm.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) RegexpFlagRealm.parse mode src
        RegexpFlagRealm.PairFlow.Complete := by
  rw [← RegexpFlagRealm.PairFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_build :
    StringBuild.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringBuild.parse mode src
        StringBuild.BuildFlow.Complete := by
  rw [← StringBuild.BuildFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem keyed_each :
    KeyedEach.Pass mode src ↔
      Accepted sys s KeyedEach.lexAll KeyedEach.parse mode src
        (fun p => ∃ t, KeyedEachComposition.File mode p t) := by
  rw [← KeyedEachComposition.pass_iff]
  exact execution

theorem keyed_iterator :
    KeyedIterator.Pass mode src ↔
      Accepted sys s KeyedIterator.lexAll KeyedIterator.parse mode src
        (fun p => ∃ t, KeyedIteratorComposition.File p t) := by
  rw [← KeyedIteratorComposition.pass_iff]
  exact execution

theorem keyed_resume :
    KeyedResume.Pass mode src ↔
      Accepted sys s KeyedResume.lexAll KeyedResume.parse mode src
        (fun p => ∃ t, KeyedResumeComposition.File p t) := by
  rw [← KeyedResumeComposition.pass_iff]
  exact execution

theorem keyed_resume_metadata :
    KeyedResumeMetadata.Pass mode src ↔
      Accepted sys s KeyedResumeMetadata.lexAll KeyedResumeMetadata.parse mode src
        KeyedResumeMetadataComposition.File := by
  rw [accepted_iff, ← KeyedResumeMetadataComposition.pass_iff]
  rfl

theorem typed_ctor_backed :
    TypedCtorBacked.Pass mode src ↔
      Accepted sys s TypedCtorBacked.lexAll TypedCtorBacked.parse mode src
        TypedCtorBackedComposition.Checked := by
  rw [accepted_iff, ← TypedCtorBackedComposition.pass_iff]
  rfl

theorem typed_ctor_subclass :
    TypedCtorSubclass.Pass mode src ↔
      Accepted sys s TypedCtorSubclass.lexAll TypedCtorSubclass.parse mode src
        TypedCtorSubclassComposition.Checked := by
  rw [accepted_iff, ← TypedCtorSubclassComposition.pass_iff]
  rfl

theorem typed_static_gate :
    TypedStaticGate.Pass mode src ↔
      Accepted sys s TypedStaticGate.lexAll TypedStaticGate.parse mode src
        TypedStaticGateComposition.Checked := by
  rw [accepted_iff, ← TypedStaticGateComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
