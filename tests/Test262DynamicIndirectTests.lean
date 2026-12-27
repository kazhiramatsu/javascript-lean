import Test262DynamicIndirect
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicIndirect.Tests

private def files (main dep leaf : String) : List Modules.File :=
  [⟨"./run.js",main⟩,⟨"./start.js",dep⟩,⟨"./end.js",leaf⟩]
private def beginScript := "import('./start.js').then(async ns=>{"
private def properties := "assert.sameValue(Promise.resolve(ns.default),ns.default);assert.sameValue(Object.getPrototypeOf(ns.default),Promise.prototype);assert.sameValue(ns.default.constructor,Promise);"
private def endScript := "var result=await ns.default;assert.sameValue(result.default,9);}).then($DONE,$DONE);"
private def text := beginScript ++ properties ++ endScript
private def dep := "export default import('./end.js');"
private def leaf := "export default 9;"

theorem success : ∀ strict, Pass strict (files text dep leaf) := sound (by kernel_rfl)
theorem failure : check (files text dep "export default 8;") = false := by kernel_rfl

theorem awaits_early :
    check (files text "export default await import('./end.js');" leaf) = false := by kernel_rfl

theorem exported_other :
    check (files text "export var p=import('./end.js');" leaf) = false := by kernel_rfl

theorem different_leaf :
    check (files text "export default import('./start.js');" leaf) = false := by kernel_rfl

theorem extra_module_action :
    check (files text (dep ++ "throw 1;") leaf) = false := by kernel_rfl

theorem missing_callback :
    check (files (beginScript ++ properties ++
      "var result=await ns.default;assert.sameValue(result.default,9);}).then($DONE);")
      dep leaf) = false := by kernel_rfl

theorem wrong_object :
    check (files (beginScript ++ properties ++
      "var result=await ns.default;assert.sameValue(ns.default,9);}).then($DONE,$DONE);")
      dep leaf) = false := by kernel_rfl

theorem lost_constructor :
    check (files (beginScript ++
      "assert.sameValue(Promise.resolve(ns.default),ns.default);assert.sameValue(Object.getPrototypeOf(ns.default),Promise.prototype);" ++
      endScript) dep leaf) = false := by kernel_rfl

theorem split_arrow : check (files
    ("import('./start.js').then(async ns\n=>{" ++ properties ++ endScript)
    dep leaf) = false := by kernel_rfl

theorem extra_job : check (files (text ++ "$DONE();") dep leaf) = false := by kernel_rfl

theorem before : ∃ e s, Paused .innerFirst e s ∧
    s.queue = [(.resume,inner),(.adopt,.fulfilled (.promise 4))] := by
  obtain ⟨e,s,h⟩ := pause .innerFirst
  exact ⟨e,s,h,h.order⟩

theorem later : ∃ e s, Paused .afterAdoption e s ∧
    s.queue = [(.adopt,.fulfilled (.promise 4))] ∧ resume s true = none := by
  obtain ⟨e,s,h⟩ := pause .afterAdoption
  exact ⟨e,s,h,h.order,(h.pending rfl).1⟩

end JsProof.Test262.DynamicIndirect.Tests

#print axioms JsProof.Test262.DynamicNativePromise.field
#print axioms JsProof.Test262.DynamicNativePromise.prototype
#print axioms JsProof.Test262.DynamicNativePromise.sameConstructor
#print axioms JsProof.Test262.DynamicNativePromise.resolve
#print axioms JsProof.Test262.DynamicNativePromise.inspect
#print axioms JsProof.Test262.DynamicNativePromise.Intrinsics
#print axioms JsProof.Test262.DynamicNativePromise.native
#print axioms JsProof.Test262.DynamicNativePromise.Observed
#print axioms JsProof.Test262.DynamicNativePromise.available
#print axioms JsProof.Test262.DynamicNativePromise.absent
#print axioms JsProof.Test262.DynamicIndirect.Export
#print axioms JsProof.Test262.DynamicIndirect.key
#print axioms JsProof.Test262.DynamicIndirect.Export.project
#print axioms JsProof.Test262.DynamicIndirect.Export.db
#print axioms JsProof.Test262.DynamicIndirect.Extended
#print axioms JsProof.Test262.DynamicIndirect.Binding
#print axioms JsProof.Test262.DynamicIndirect.Extended.cell
#print axioms JsProof.Test262.DynamicIndirect.Extended.read
#print axioms JsProof.Test262.DynamicIndirect.start
#print axioms JsProof.Test262.DynamicIndirect.finish
#print axioms JsProof.Test262.DynamicIndirect.bindDefault
#print axioms JsProof.Test262.DynamicIndirect.perform
#print axioms JsProof.Test262.DynamicIndirect.model
#print axioms JsProof.Test262.DynamicIndirect.execute
#print axioms JsProof.Test262.DynamicIndirect.began
#print axioms JsProof.Test262.DynamicIndirect.reached
#print axioms JsProof.Test262.DynamicIndirect.finish_cell
#print axioms JsProof.Test262.DynamicIndirect.other_cell
#print axioms JsProof.Test262.DynamicIndirect.once
#print axioms JsProof.Test262.DynamicIndirect.Before
#print axioms JsProof.Test262.DynamicIndirect.Phase
#print axioms JsProof.Test262.DynamicIndirect.advance
#print axioms JsProof.Test262.DynamicIndirect.progress
#print axioms JsProof.Test262.DynamicIndirect.valid
#print axioms JsProof.Test262.DynamicIndirect.link
#print axioms JsProof.Test262.DynamicIndirect.Issued
#print axioms JsProof.Test262.DynamicIndirect.linked
#print axioms JsProof.Test262.DynamicIndirect.Issued.pending
#print axioms JsProof.Test262.DynamicIndirect.Reaction
#print axioms JsProof.Test262.DynamicIndirect.Engine
#print axioms JsProof.Test262.DynamicIndirect.Timing
#print axioms JsProof.Test262.DynamicIndirect.Timing.ready
#print axioms JsProof.Test262.DynamicIndirect.outer
#print axioms JsProof.Test262.DynamicIndirect.inner
#print axioms JsProof.Test262.DynamicIndirect.subscribed
#print axioms JsProof.Test262.DynamicIndirect.startJobs
#print axioms JsProof.Test262.DynamicIndirect.launch
#print axioms JsProof.Test262.DynamicIndirect.adopt
#print axioms JsProof.Test262.DynamicIndirect.resume
#print axioms JsProof.Test262.DynamicIndirect.proceed
#print axioms JsProof.Test262.DynamicIndirect.forward
#print axioms JsProof.Test262.DynamicIndirect.Report
#print axioms JsProof.Test262.DynamicIndirect.done
#print axioms JsProof.Test262.DynamicIndirect.drive
#print axioms JsProof.Test262.DynamicIndirect.pauseQueue
#print axioms JsProof.Test262.DynamicIndirect.Paused
#print axioms JsProof.Test262.DynamicIndirect.pause
#print axioms JsProof.Test262.DynamicIndirect.Delivered
#print axioms JsProof.Test262.DynamicIndirect.Paused.propagated
#print axioms JsProof.Test262.DynamicIndirect.Paused.transient
#print axioms JsProof.Test262.DynamicIndirect.Paused.pending
#print axioms JsProof.Test262.DynamicIndirect.expected
#print axioms JsProof.Test262.DynamicIndirect.Complete
#print axioms JsProof.Test262.DynamicIndirect.Trace
#print axioms JsProof.Test262.DynamicIndirect.trace
#print axioms JsProof.Test262.DynamicIndirect.refuted
#print axioms JsProof.Test262.DynamicIndirect.comparison
#print axioms JsProof.Test262.DynamicIndirect.identityChecks
#print axioms JsProof.Test262.DynamicIndirect.identities
#print axioms JsProof.Test262.DynamicIndirect.finalCheck
#print axioms JsProof.Test262.DynamicIndirect.callback
#print axioms JsProof.Test262.DynamicIndirect.binding
#print axioms JsProof.Test262.DynamicIndirect.endThen
#print axioms JsProof.Test262.DynamicIndirect.Program
#print axioms JsProof.Test262.DynamicIndirect.parse
#print axioms JsProof.Test262.DynamicIndirect.script
#print axioms JsProof.Test262.DynamicIndirect.Parsed
#print axioms JsProof.Test262.DynamicIndirect.both
#print axioms JsProof.Test262.DynamicIndirect.expression
#print axioms JsProof.Test262.DynamicIndirect.body
#print axioms JsProof.Test262.DynamicIndirect.body_read
#print axioms JsProof.Test262.DynamicIndirect.Trial
#print axioms JsProof.Test262.DynamicIndirect.Trial.claim
#print axioms JsProof.Test262.DynamicIndirect.Trial.passed
#print axioms JsProof.Test262.DynamicIndirect.evaluate
#print axioms JsProof.Test262.DynamicIndirect.Graph
#print axioms JsProof.Test262.DynamicIndirect.graph
#print axioms JsProof.Test262.DynamicIndirect.client
#print axioms JsProof.Test262.DynamicIndirect.Graph.completed
#print axioms JsProof.Test262.DynamicIndirect.Graph.actual_value
#print axioms JsProof.Test262.DynamicIndirect.Graph.wrong_value
#print axioms JsProof.Test262.DynamicIndirect.check
#print axioms JsProof.Test262.DynamicIndirect.Completed
#print axioms JsProof.Test262.DynamicIndirect.Pass
#print axioms JsProof.Test262.DynamicIndirect.sound
#print axioms JsProof.Test262.DynamicIndirect.Completed.success
#print axioms JsProof.Test262.DynamicIndirect.Tests.success
#print axioms JsProof.Test262.DynamicIndirect.Tests.failure
#print axioms JsProof.Test262.DynamicIndirect.Tests.awaits_early
#print axioms JsProof.Test262.DynamicIndirect.Tests.exported_other
#print axioms JsProof.Test262.DynamicIndirect.Tests.different_leaf
#print axioms JsProof.Test262.DynamicIndirect.Tests.extra_module_action
#print axioms JsProof.Test262.DynamicIndirect.Tests.missing_callback
#print axioms JsProof.Test262.DynamicIndirect.Tests.wrong_object
#print axioms JsProof.Test262.DynamicIndirect.Tests.lost_constructor
#print axioms JsProof.Test262.DynamicIndirect.Tests.split_arrow
#print axioms JsProof.Test262.DynamicIndirect.Tests.extra_job
#print axioms JsProof.Test262.DynamicIndirect.Tests.before
#print axioms JsProof.Test262.DynamicIndirect.Tests.later
