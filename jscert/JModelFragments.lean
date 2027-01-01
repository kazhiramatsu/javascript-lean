import JModelRequests
import JModelContexts
import FlowClassErrorFile
import FlowClassCallFile
import FlowClassParentFile
import FlowDynamicOptionAbrupt
import FlowDynamicOptionFaultFile
import FlowDynamicOptionLoadFile
import FlowDynamicOptionOrderFile
import FlowTemporalDistanceFile
import FlowTemporalWrapFile
import FlowAsyncSpreadFile
import FlowAsyncQueueFile
import FlowAsyncRequestsFile
import FlowAsyncBrandFile
import FlowClassYieldSpreadFile
import FlowTemporalPairFile

/-!
A source reader checks the leaves and reassembles the full Script spelling.
The client relations retain the selected mode, effects and final observations
for class calls, import options, async spread and calendar loops.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem super_failure :
    SuperErrors.Pass mode src ↔
      Accepted sys s SuperErrors.lexAll SuperErrors.parse mode src
        (fun p => ∃ t, SuperErrors.ErrorFlow.Execution mode p t) := by
  rw [← SuperErrors.ErrorFlow.pass_iff]
  exact execution

theorem super_dispatch :
    SuperCalls.Pass mode src ↔
      Accepted sys s SuperCalls.lexAll SuperCalls.parse mode src
        (fun p => ∃ t, SuperCalls.CallFlow.Execution mode p t) := by
  rw [← SuperCalls.CallFlow.pass_iff]
  exact execution

theorem class_parent :
    ClassSuper.Pass mode src ↔
      Accepted sys s ClassSuper.lexAll ClassSuper.parse mode src
        (fun p => ∃ t, ClassSuper.ParentFlow.Execution mode p t) := by
  rw [← ClassSuper.ParentFlow.pass_iff]
  exact execution

theorem async_spread {helper} :
    AsyncSpread.Pass helper mode src ↔
      Accepted sys s AsyncSpread.lexAll AsyncSpread.parse mode src
        (fun p => AsyncSpreadComposition.Passes p helper) := by
  rw [accepted_iff, ← AsyncSpreadComposition.pass_iff]
  rfl

theorem async_queue :
    AsyncGeneratorQueue.Pass mode src ↔
      Accepted sys s AsyncGeneratorQueue.lexAll AsyncGeneratorQueue.parse mode src
        (fun p => (AsyncQueueComposition.implementation p).Passes) := by
  rw [accepted_iff, ← AsyncQueueComposition.pass_iff]
  rfl

theorem async_requests {helper} :
    AsyncGeneratorRequests.Pass helper mode src ↔
      Accepted sys s AsyncGeneratorRequests.lexAll (AsyncGeneratorRequests.parse helper) mode src
        (fun p => (AsyncRequestsComposition.implementation p).Passes) := by
  rw [accepted_iff, ← AsyncRequestsComposition.pass_iff]
  rfl

theorem async_brand :
    AsyncGeneratorBrand.Pass mode src ↔
      Accepted sys s AsyncGeneratorBrand.lexAll AsyncGeneratorBrand.parse mode src
        (fun p => (AsyncBrandComposition.implementation p).Passes) := by
  rw [accepted_iff, ← AsyncBrandComposition.pass_iff]
  rfl

theorem yield_spread :
    YieldSpread.Pass mode src ↔
      Accepted sys s YieldSpread.lexAll YieldSpread.parse mode src
        (fun p => p.valid = true ∧ ∃ out, YieldSpread.YieldFlow.Executed p out out.2.data) := by
  rw [accepted_iff, ← YieldSpread.YieldFlow.pass_iff]
  rfl

open Flow (Runs)

theorem temporal_distance :
    TemporalDistance.Staged.Pass mode src ↔
      ∃ header body c items, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks (TemporalDistance.read c) true tree) s (items,body) s) ∧
        TemporalDistanceComposition.File mode c items := by
  rw [← TemporalDistanceComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm Iff.rfl))

theorem temporal_wrap :
    TemporalWrap.Staged.Pass mode src ↔
      ∃ header body c items p, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks (TemporalWrap.read c) true tree) s (items,body) s) ∧
        Runs sys (resolveInput (TemporalWrap.assemble items)) s p s ∧
        TemporalWrapComposition.File mode c p := by
  rw [← TemporalWrapComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm (and_congr resolve_iff.symm Iff.rfl)))

theorem temporal_pair :
    TemporalPair.Staged.Pass mode src ↔
      ∃ header body c items p, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks (TemporalPair.read c) true tree) s (items,body) s) ∧
        Runs sys (resolveInput (TemporalPair.assemble items)) s p s ∧
        TemporalPairComposition.File mode c p := by
  rw [← TemporalPairComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm (and_congr resolve_iff.symm Iff.rfl)))

variable {files : List Modules.File}

theorem option_abrupt :
    DynamicOption.Abrupt.Pass mode src ↔
      ∃ p, Runs sys (resolveInput (DynamicOption.Abrupt.readSource mode src)) s p s ∧
        DynamicOptionComposition.Abrupt.Completed mode src p := by
  rw [← DynamicOptionComposition.Abrupt.pass_iff]
  exact exists_congr fun _ => ⟨fun h => ⟨resolve_iff.mpr h.parsed,h⟩,And.right⟩

theorem option_fault :
    DynamicOption.Fault.Pass mode src ↔
      ∃ p w js t, Runs sys (resolveInput (DynamicOption.Fault.Read.source mode src)) s p s ∧
        DynamicOptionComposition.Fault.Accounted p w js t := by
  rw [← DynamicOptionComposition.Fault.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr resolve_iff.symm Iff.rfl

theorem option_load :
    DynamicOption.Load.Pass mode files ↔
      ∃ root dep p m, Runs sys (entryFile files) s (root,[dep]) s ∧
        DynamicOptionComposition.Load.Completed mode root dep p m := by
  rw [← DynamicOptionComposition.Load.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr entry_iff.symm Iff.rfl

theorem option_order :
    DynamicOption.Order.Pass mode files ↔
      ∃ root p, Runs sys (entryFile files) s (root,[]) s ∧
        DynamicOptionComposition.Order.Completed mode root.source p := by
  rw [← DynamicOptionComposition.Order.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr entry_iff.symm Iff.rfl

end JsProof.JSCert.Registered.Files
