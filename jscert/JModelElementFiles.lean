import JModelFiles
import JModelNumbers
import FlowClassPrivateMembersFile
import FlowClassPrivateSharedFile
import FlowClassPrivateFieldsFile
import FlowClassPrivateBaseFile
import FlowAsyncForbiddenFile
import FlowFunctionForbiddenFile
import FlowGeneratorMetaFile
import FlowAsyncMetaFile
import FlowTemporalAccessorFile
import FlowTemporalDeltaFile
import FlowTemporalPrecisionFile

/-!
Private fields, generator metadata and Temporal records retain their
initialization, call order and error conditions. Precision certificates
also preserve the operations actually reached by the example.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem class_private_members :
    ClassPrivateMembers.Pass mode src ↔
      Accepted sys s ClassPrivateMembers.lexAll ClassPrivateMembers.parse mode src
        (fun p => ∃ h, ClassPrivateMembers.MemberFlow.Execution p h) := by
  rw [← ClassPrivateMembers.MemberFlow.pass_iff]
  exact execution

theorem class_private_shared :
    ClassPrivateShared.Pass mode src ↔
      Accepted sys s ClassPrivateShared.lexAll ClassPrivateShared.parse mode src
        (fun p => ∃ h, ClassPrivateShared.SharedFlow.Execution p h) := by
  rw [← ClassPrivateShared.SharedFlow.pass_iff]
  exact execution

theorem class_private_fields :
    ClassPrivateFields.Pass mode src ↔
      Accepted sys s ClassPrivateFields.lexAll ClassPrivateFields.parse mode src
        (fun p => ∃ h, ClassPrivateFields.FieldFlow.Execution mode p h) := by
  rw [← ClassPrivateFields.FieldFlow.pass_iff]
  exact execution

theorem class_private_base :
    ClassPrivateBase.Pass mode src ↔
      Accepted sys s ClassPrivateBase.lexAll ClassPrivateBase.parse mode src
        (fun p => ∃ h, ClassPrivateBase.BaseFlow.Execution p h) := by
  rw [← ClassPrivateBase.BaseFlow.pass_iff]
  exact execution

theorem async_forbidden :
    AsyncForbidden.Pass mode src ↔
      Accepted sys s AsyncForbidden.lexAll AsyncForbidden.parse mode src
        (fun p => AsyncForbiddenComposition.Success p mode) := by
  rw [accepted_iff, ← AsyncForbiddenComposition.pass_iff]
  rfl

theorem function_restricted :
    FunctionRestricted.Pass mode src ↔
      Accepted sys s FunctionRestricted.lexAll FunctionRestricted.parse mode src
        (fun p => FunctionForbiddenComposition.Success p mode) := by
  rw [accepted_iff, ← FunctionForbiddenComposition.pass_iff]
  rfl

theorem generator_meta {helper} :
    GeneratorMeta.Pass helper mode src ↔
      Accepted sys s GeneratorMeta.lexAll GeneratorMeta.parse mode src
        (GeneratorMetaComposition.Success helper) := by
  rw [accepted_iff, ← GeneratorMetaComposition.pass_iff]
  rfl

theorem async_meta {policy} :
    AsyncMeta.Pass policy mode src ↔
      Accepted sys s AsyncMeta.lexAll AsyncMeta.parse mode src
        (AsyncMetaComposition.Success policy) := by
  rw [accepted_iff, ← AsyncMetaComposition.pass_iff]
  rfl

theorem temporal_accessor :
    TemporalAccessor.Pass mode src ↔
      Accepted sys s TemporalAccessor.lexAll TemporalAccessor.parse mode src
        (TemporalAccessorComposition.File mode) := by
  rw [accepted_iff, ← TemporalAccessorComposition.pass_iff]
  rfl

theorem temporal_delta :
    TemporalDelta.Pass mode src ↔
      Accepted sys s TemporalDelta.lexAll TemporalDelta.parse mode src
        (TemporalDeltaComposition.File mode) := by
  rw [accepted_iff, ← TemporalDeltaComposition.pass_iff]
  rfl

/-- The precision reader uses the standalone binary64 implementation.
The same token stream produces the same value and residual input with
the arithmetic of the pinned object model, including failed parses. -/
def profileAmount : TemporalLex.Reader Values.Number := fun ts => do
  let (n,rest) ← TemporalPrecision.Read.number ts
  if let some more := TemporalLex.take [.plus] rest then
    let (m,tail) ← TemporalPrecision.Read.number more
    return (← Compound.ArithmeticNumber.sum n m,tail)
  return (n,rest)

theorem precision_amount (ts : TemporalPrecision.Tokens) :
    TemporalPrecision.Read.amount ts = profileAmount ts := by
  rfl

theorem temporal_precision {helper} :
    TemporalPrecision.Certified helper mode src ↔
      Accepted sys s TemporalPrecision.lexAll TemporalPrecision.parse mode src
        (fun p => TemporalPrecisionComposition.File helper mode p ∧
          TemporalPrecisionComposition.Realized helper mode p) := by
  rw [accepted_iff, ← TemporalPrecisionComposition.certified_iff]
  rfl

end JsProof.JSCert.Registered.Files
