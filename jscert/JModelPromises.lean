import JModelFiles
import FlowClassKeyFile
import FlowClassValueFile
import FlowClassSpecial
import FlowClassShapeFile
import FlowClassKeyResult
import FlowClassUnboundFile
import FlowTemporalStringOptionFile
import FlowTemporalDurationRejectFile
import FlowTemporalRecordFile
import FlowPromiseCallableFile
import FlowPromiseBarrierFile
import FlowPromiseExecutorFile
import FlowPromiseTryFile
import FlowPromiseStaticFile
import FlowAsyncPromiseTryFile
import FlowAsyncPromiseOrderFile

/-!
The trace witness keeps each class or promise outcome together with
the parsed program and the same effective Script. The parser selects
helper-dependent grammars before the promise queue starts.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem field_key {helpers} :
    ClassFieldKeys.Pass helpers mode src ↔
      Accepted sys s ClassFieldKeys.lexAll ClassFieldKeys.parse mode src
        (fun p => ∃ t, p.compare.isSome = helpers ∧ ClassFieldKeys.KeyFlow.Executed p t) := by
  rw [← ClassFieldKeys.KeyFlow.pass_iff]
  exact execution

theorem field_value :
    ClassFieldValue.Pass mode src ↔
      Accepted sys s ClassFieldValue.lexAll ClassFieldValue.parse mode src
        (fun p => ∃ t, ClassFieldValue.ValueFlow.Executed p t) := by
  rw [← ClassFieldValue.ValueFlow.pass_iff]
  exact execution

theorem field_special {helpers} :
    ClassSpecial.Pass helpers mode src ↔
      Accepted sys s ClassSpecial.lexAll ClassSpecial.parse mode src
        (ClassSpecial.SpecialFlow.Success helpers) := by
  rw [accepted_iff, ← ClassSpecial.SpecialFlow.pass_iff]
  rfl

theorem field_shape :
    ClassShape.Pass mode src ↔
      Accepted sys s ClassShape.lexAll ClassShape.parse mode src
        (fun p => ∃ t, ClassShape.ShapeFlow.Executed p t) := by
  rw [← ClassShape.ShapeFlow.pass_iff]
  exact execution

theorem reference_key :
    SuperKey.Pass mode src ↔
      Accepted sys s SuperKey.lexAll SuperKey.parse mode src
        (fun p => ∃ t, SuperKey.KeyFlow.Executed p t) := by
  rw [← SuperKey.KeyFlow.pass_iff]
  exact execution

theorem unbound_super :
    SuperUnbound.Pass mode src ↔
      Accepted sys s SuperUnbound.lexAll SuperUnbound.parse mode src
        SuperUnbound.UnboundFlow.Accepted := by
  rw [accepted_iff, ← SuperUnbound.UnboundFlow.pass_iff]
  rfl

theorem temporal_string_options :
    TemporalStringOption.Pass mode src ↔
      Accepted sys s TemporalStringOption.lexAll TemporalStringOption.parse mode src
        (TemporalStringOptionComposition.File mode) := by
  rw [accepted_iff, ← TemporalStringOptionComposition.pass_iff]
  rfl

theorem temporal_rejection :
    TemporalDurationReject.Pass mode src ↔
      Accepted sys s TemporalDurationReject.lexAll TemporalDurationReject.parse mode src
        (TemporalDurationRejectComposition.File mode) := by
  rw [accepted_iff, ← TemporalDurationRejectComposition.pass_iff]
  rfl

theorem temporal_record {helpers} :
    TemporalRecord.Pass helpers mode src ↔
      Accepted sys s TemporalRecord.lexAll TemporalRecord.parse mode src
        (TemporalRecordComposition.File helpers mode) := by
  rw [accepted_iff, ← TemporalRecordComposition.pass_iff]
  rfl

theorem promise_identity {helper} :
    PromiseCallable.Pass helper mode src ↔
      Accepted sys s PromiseCallable.lexAll PromiseCallable.parse mode src
        (fun p => ∃ t, PromiseCallableComposition.Trace helper p t) := by
  rw [← PromiseCallableComposition.pass_iff]
  exact execution

theorem promise_barrier {helper} :
    PromiseBarrier.Pass helper mode src ↔
      Accepted sys s PromiseBarrier.lexAll PromiseBarrier.parse mode src
        (fun p => ∃ t, PromiseBarrierComposition.Trace helper p t) := by
  rw [← PromiseBarrierComposition.pass_iff]
  exact execution

theorem promise_executor :
    PromiseExecutor.Pass mode src ↔
      Accepted sys s PromiseExecutor.lexAll PromiseExecutor.parse mode src
        (fun p => ∃ t, PromiseExecutorComposition.Trace p t) := by
  rw [← PromiseExecutorComposition.pass_iff]
  exact execution

theorem promise_try :
    PromiseTry.Pass mode src ↔
      Accepted sys s PromiseTry.lexAll PromiseTry.parse mode src
        (fun p => ∃ t, PromiseTryComposition.Trace p t) := by
  rw [← PromiseTryComposition.pass_iff]
  exact execution

theorem promise_static :
    PromiseStatic.Pass mode src ↔
      Accepted sys s PromiseStatic.lexAll PromiseStatic.parse mode src
        (fun p => ∃ t, PromiseStaticComposition.Trace p t) := by
  rw [← PromiseStaticComposition.pass_iff]
  exact execution

theorem async_promise_try {helpers} :
    AsyncPromiseTry.Pass helpers mode src ↔
      Accepted sys s AsyncPromiseTry.lexAll (AsyncPromiseTry.parse helpers) mode src
        (fun p => ∃ t, AsyncPromiseTryComposition.Trace p t) := by
  rw [← AsyncPromiseTryComposition.pass_iff]
  exact execution

theorem async_promise_order {compare} :
    AsyncPromiseOrder.Pass compare mode src ↔
      Accepted sys s AsyncPromiseOrder.lexAll (AsyncPromiseOrder.parse compare) mode src
        (fun p => ∃ t, AsyncPromiseOrderComposition.Trace p t) := by
  rw [← AsyncPromiseOrderComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files
