import Test262DynamicErrored
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicErrored.Tests

private def source (steps : String) := "asyncTest(async function(){" ++ steps ++ "});"
private def checked := "await assert.throwsAsync(Error,()=>import('./f.js'));"
private def named := "await assert.throwsAsync(Error,()=>import('./f.js'),'should reject');"
private def triple := source (checked ++ named ++ checked)
private def moduleText := "throw new Error('invalid input');"
private def files (root dep : String) : List Modules.File := [⟨"./run.js",root⟩,⟨"./f.js",dep⟩]

theorem three : ∀ strict, Pass strict (files triple moduleText) := sound (by kernel_rfl)

theorem separated_throw :
    check (files triple "throw/*\n*/new Error('x');") = false := by kernel_rfl

theorem one_assertion :
    check (files (source checked) moduleText) = false := by kernel_rfl

theorem another_path : check (files
    (source (checked ++ named ++ "await assert.throwsAsync(Error,()=>import('./g.js'));"))
    moduleText) = false := by kernel_rfl

theorem detached : check (files
    (source (checked ++ "assert.throwsAsync(Error,()=>import('./f.js'));"))
    moduleText) = false := by kernel_rfl

theorem line_before_arrow : check (files
    (source (checked ++ "await assert.throwsAsync(Error,()\n=>import('./f.js'));"))
    moduleText) = false := by kernel_rfl

theorem async_line : check (files
    ("asyncTest(async\nfunction(){" ++ checked ++ named ++ "});")
    moduleText) = false := by kernel_rfl

theorem duplicate_done : check (files (triple ++ "$DONE();") moduleText) = false := by kernel_rfl

theorem wrong_dependency : check (files triple "throw new TypeError('x');") = false := by kernel_rfl

theorem not_thrown : check (files triple "new Error('x');") = false := by kernel_rfl

theorem second_effect : check (files triple (moduleText ++ "$DONE();")) = false := by kernel_rfl

theorem wrong_object (msg : Values.Text) (early : Bool) :
    ∃ report, throwsAsync (cause msg).heap early (.rejected (.object 0)) = some report ∧
      Observed (.rejected (.object 0)) ModuleDynamic.assertionFailed report := by
  obtain ⟨r,step,post⟩ := assertion _ (detects msg).1 early (.object 0)
  exact ⟨r,step,post⟩

end JsProof.Test262.DynamicErrored.Tests

#print axioms JsProof.Test262.DynamicErrored.Heap
#print axioms JsProof.Test262.DynamicErrored.errorCtor
#print axioms JsProof.Test262.DynamicErrored.errorProto
#print axioms JsProof.Test262.DynamicErrored.initial
#print axioms JsProof.Test262.DynamicErrored.error
#print axioms JsProof.Test262.DynamicErrored.Failure
#print axioms JsProof.Test262.DynamicErrored.Failure.outcome
#print axioms JsProof.Test262.DynamicErrored.raise
#print axioms JsProof.Test262.DynamicErrored.cause
#print axioms JsProof.Test262.DynamicErrored.Created
#print axioms JsProof.Test262.DynamicErrored.created
#print axioms JsProof.Test262.DynamicErrored.validPromise
#print axioms JsProof.Test262.DynamicErrored.accepts
#print axioms JsProof.Test262.DynamicErrored.detects
#print axioms JsProof.Test262.DynamicErrored.Action
#print axioms JsProof.Test262.DynamicErrored.model
#print axioms JsProof.Test262.DynamicErrored.evaluate
#print axioms JsProof.Test262.DynamicErrored.evaluated
#print axioms JsProof.Test262.DynamicErrored.final_state
#print axioms JsProof.Test262.DynamicErrored.evaluated_cause
#print axioms JsProof.Test262.DynamicErrored.Handler
#print axioms JsProof.Test262.DynamicErrored.Engine
#print axioms JsProof.Test262.DynamicErrored.start
#print axioms JsProof.Test262.DynamicErrored.adopt
#print axioms JsProof.Test262.DynamicErrored.launch
#print axioms JsProof.Test262.DynamicErrored.forward
#print axioms JsProof.Test262.DynamicErrored.predicate
#print axioms JsProof.Test262.DynamicErrored.complete
#print axioms JsProof.Test262.DynamicErrored.Report
#print axioms JsProof.Test262.DynamicErrored.resume
#print axioms JsProof.Test262.DynamicErrored.prepare
#print axioms JsProof.Test262.DynamicErrored.captured
#print axioms JsProof.Test262.DynamicErrored.prepared
#print axioms JsProof.Test262.DynamicErrored.throwsAsync
#print axioms JsProof.Test262.DynamicErrored.Observed
#print axioms JsProof.Test262.DynamicErrored.assertion
#print axioms JsProof.Test262.DynamicErrored.Cache
#print axioms JsProof.Test262.DynamicErrored.enter
#print axioms JsProof.Test262.DynamicErrored.publish
#print axioms JsProof.Test262.DynamicErrored.cached
#print axioms JsProof.Test262.DynamicErrored.atCount
#print axioms JsProof.Test262.DynamicErrored.first_rejection
#print axioms JsProof.Test262.DynamicErrored.unchanged
#print axioms JsProof.Test262.DynamicErrored.publication
#print axioms JsProof.Test262.DynamicErrored.requests
#print axioms JsProof.Test262.DynamicErrored.History
#print axioms JsProof.Test262.DynamicErrored.blank
#print axioms JsProof.Test262.DynamicErrored.forwardToHelper
#print axioms JsProof.Test262.DynamicErrored.History.increment
#print axioms JsProof.Test262.DynamicErrored.rejected
#print axioms JsProof.Test262.DynamicErrored.fulfilled
#print axioms JsProof.Test262.DynamicErrored.Session
#print axioms JsProof.Test262.DynamicErrored.turn
#print axioms JsProof.Test262.DynamicErrored.series
#print axioms JsProof.Test262.DynamicErrored.After
#print axioms JsProof.Test262.DynamicErrored.series_ok
#print axioms JsProof.Test262.DynamicErrored.notify
#print axioms JsProof.Test262.DynamicErrored.Clean
#print axioms JsProof.Test262.DynamicErrored.complete_series
#print axioms JsProof.Test262.DynamicErrored.Clean.identical
#print axioms JsProof.Test262.DynamicErrored.Program
#print axioms JsProof.Test262.DynamicErrored.header
#print axioms JsProof.Test262.DynamicErrored.assertionCall
#print axioms JsProof.Test262.DynamicErrored.repeated
#print axioms JsProof.Test262.DynamicErrored.repeated_same
#print axioms JsProof.Test262.DynamicErrored.rest
#print axioms JsProof.Test262.DynamicErrored.Sequence
#print axioms JsProof.Test262.DynamicErrored.read_rest
#print axioms JsProof.Test262.DynamicErrored.parse
#print axioms JsProof.Test262.DynamicErrored.script
#print axioms JsProof.Test262.DynamicErrored.Caller
#print axioms JsProof.Test262.DynamicErrored.both
#print axioms JsProof.Test262.DynamicErrored.throwing
#print axioms JsProof.Test262.DynamicErrored.dependency
#print axioms JsProof.Test262.DynamicErrored.Throws
#print axioms JsProof.Test262.DynamicErrored.reads_throw
#print axioms JsProof.Test262.DynamicErrored.verify
#print axioms JsProof.Test262.DynamicErrored.check
#print axioms JsProof.Test262.DynamicErrored.client
#print axioms JsProof.Test262.DynamicErrored.Completed
#print axioms JsProof.Test262.DynamicErrored.verified
#print axioms JsProof.Test262.DynamicErrored.Pass
#print axioms JsProof.Test262.DynamicErrored.sound
#print axioms JsProof.Test262.DynamicErrored.Completed.shared_reason
#print axioms JsProof.Test262.DynamicErrored.Tests.three
#print axioms JsProof.Test262.DynamicErrored.Tests.separated_throw
#print axioms JsProof.Test262.DynamicErrored.Tests.one_assertion
#print axioms JsProof.Test262.DynamicErrored.Tests.another_path
#print axioms JsProof.Test262.DynamicErrored.Tests.detached
#print axioms JsProof.Test262.DynamicErrored.Tests.line_before_arrow
#print axioms JsProof.Test262.DynamicErrored.Tests.async_line
#print axioms JsProof.Test262.DynamicErrored.Tests.duplicate_done
#print axioms JsProof.Test262.DynamicErrored.Tests.wrong_dependency
#print axioms JsProof.Test262.DynamicErrored.Tests.not_thrown
#print axioms JsProof.Test262.DynamicErrored.Tests.second_effect
#print axioms JsProof.Test262.DynamicErrored.Tests.wrong_object
