import Test262Reflexivity
import Test262AsyncGeneratorQueue

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGeneratorQueue.Tests

private def read (src : String) : Option Program := do
  let .ok ts := lexAll src | none
  parse ts

private def src_pending := "var g = async function*() { throw new Test262Error(\"unexpected start\"); };\nvar it = g();\nvar promise = new Promise(function() {});\nit.return(promise).then(function(result) {\n  assert.sameValue(result.value, undefined);\n  assert.sameValue(result.done, true);\n}).then($DONE, $DONE);\n"
private def src_wrong := "var error = new Error(\"identity\");\nvar g = async function*() { throw new Test262Error(\"unexpected start\"); };\nvar it = g();\nvar promise = new Promise(function() {});\nit.throw(promise).then($DONE, function(err) {\n  assert.sameValue(err, error);\n}).then($DONE, $DONE);\n"
private def waiting : Program :=
  ⟨⟨.none,"it",.pending⟩,.trap,[⟨.wait,.item .undef true,none⟩]⟩

private def mismatch : Program :=
  ⟨⟨.error "error","it",.pending⟩,.trap,[⟨.raise .promise,.rejection false,none⟩]⟩

theorem read_pending : read src_pending = some waiting := by kernel_rfl
theorem read_wrong : read src_wrong = some mismatch := by kernel_rfl
theorem pending : ¬ waiting.Passes := Program.refuted (by kernel_rfl)
theorem wrong : ¬ mismatch.Passes := Program.refuted (by kernel_rfl)

theorem suspended :
    (waiting.engine.run 0).map (fun w =>
      (w.tasks.queue.isEmpty,w.data.log.pending,w.data.log.reports)) =
      some (true,1,[]) := by kernel_rfl

theorem reported :
    (mismatch.engine.run 2).map (fun w =>
      (w.data.log.seen,w.data.log.reports)) =
      some ([Response.reject (.promise 0)],[Async.Value.testError 4]) := by kernel_rfl

private def body (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some (_,[]) := Read.programBody .none ts | return false
  return true

theorem yield_asi :
    body "var g = async function*(){yield\n1; throw new Test262Error('trap');};" =
      false := by kernel_rfl
theorem async_asi :
    body "var g = async/*\n*/ function*(){};" = false := by kernel_rfl
theorem throw_asi :
    body "var g = async function*(){throw\nnew Test262Error('trap');};" = false := by kernel_rfl
theorem after_yield :
    body "var g = async function*(){yield 1; throw new Test262Error('trap');};" =
      true := by kernel_rfl
theorem extra_statement : read (src_wrong ++ "$DONE();") = none := by kernel_rfl
theorem missing_error :
    (Read.thrown ⟨.none,"it",.pending⟩ [⟨.word "error",false⟩]).isSome =
      false := by kernel_rfl

end JsProof.Test262.AsyncGeneratorQueue.Tests

#print axioms JsProof.Test262.AsyncGeneratorQueue.Tokens
#print axioms JsProof.Test262.AsyncGeneratorQueue.Reader
#print axioms JsProof.Test262.AsyncGeneratorQueue.lexAll
#print axioms JsProof.Test262.AsyncGeneratorQueue.Declaration
#print axioms JsProof.Test262.AsyncGeneratorQueue.PromiseSetup
#print axioms JsProof.Test262.AsyncGeneratorQueue.Scope
#print axioms JsProof.Test262.AsyncGeneratorQueue.Cleanup
#print axioms JsProof.Test262.AsyncGeneratorQueue.SourceBody
#print axioms JsProof.Test262.AsyncGeneratorQueue.Reason
#print axioms JsProof.Test262.AsyncGeneratorQueue.Request
#print axioms JsProof.Test262.AsyncGeneratorQueue.Expectation
#print axioms JsProof.Test262.AsyncGeneratorQueue.Link
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.sameLine
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.endStatement
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.stringArg
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.declaration
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.promiseSetup
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.scope
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.endAssertion
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.same
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.named
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.trap
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.keyword
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.exit
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.handler
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.programBody
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.external
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.thrown
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.request
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.boolean
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.field
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.expected
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.release
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.links
#print axioms JsProof.Test262.AsyncGeneratorQueue.parse
#print axioms JsProof.Test262.AsyncGeneratorQueue.Read.nonempty
#print axioms JsProof.Test262.AsyncGeneratorQueue.parsed
#print axioms JsProof.Test262.AsyncGeneratorQueue.Reason.value
#print axioms JsProof.Test262.AsyncGeneratorQueue.Response
#print axioms JsProof.Test262.AsyncGeneratorQueue.Response.result
#print axioms JsProof.Test262.AsyncGeneratorQueue.Response.supported
#print axioms JsProof.Test262.AsyncGeneratorQueue.Expectation.response
#print axioms JsProof.Test262.AsyncGeneratorQueue.Exit
#print axioms JsProof.Test262.AsyncGeneratorQueue.Exit.response
#print axioms JsProof.Test262.AsyncGeneratorQueue.Exit.received
#print axioms JsProof.Test262.AsyncGeneratorQueue.Cursor
#print axioms JsProof.Test262.AsyncGeneratorQueue.Operand
#print axioms JsProof.Test262.AsyncGeneratorQueue.Continuation
#print axioms JsProof.Test262.AsyncGeneratorQueue.Command
#print axioms JsProof.Test262.AsyncGeneratorQueue.Step
#print axioms JsProof.Test262.AsyncGeneratorQueue.finish
#print axioms JsProof.Test262.AsyncGeneratorQueue.handle
#print axioms JsProof.Test262.AsyncGeneratorQueue.Cursor.fail
#print axioms JsProof.Test262.AsyncGeneratorQueue.Cursor.advance
#print axioms JsProof.Test262.AsyncGeneratorQueue.Cursor.returning
#print axioms JsProof.Test262.AsyncGeneratorQueue.beginRequest
#print axioms JsProof.Test262.AsyncGeneratorQueue.resume
#print axioms JsProof.Test262.AsyncGeneratorQueue.skip_start
#print axioms JsProof.Test262.AsyncGeneratorQueue.pending_is_reason
#print axioms JsProof.Test262.AsyncGeneratorQueue.completed_throw
#print axioms JsProof.Test262.AsyncGeneratorQueue.completed_next
#print axioms JsProof.Test262.AsyncGeneratorQueue.awaiting_return
#print axioms JsProof.Test262.AsyncGeneratorQueue.unwrap_before_handler
#print axioms JsProof.Test262.AsyncGeneratorQueue.catch_success
#print axioms JsProof.Test262.AsyncGeneratorQueue.catch_rejection
#print axioms JsProof.Test262.AsyncGeneratorQueue.catch_skips_return
#print axioms JsProof.Test262.AsyncGeneratorQueue.save_completion
#print axioms JsProof.Test262.AsyncGeneratorQueue.restore_completion
#print axioms JsProof.Test262.AsyncGeneratorQueue.replace_completion
#print axioms JsProof.Test262.AsyncGeneratorQueue.override_completion
#print axioms JsProof.Test262.AsyncGeneratorQueue.Continuation.rank
#print axioms JsProof.Test262.AsyncGeneratorQueue.Command.rank
#print axioms JsProof.Test262.AsyncGeneratorQueue.Continuation.bound
#print axioms JsProof.Test262.AsyncGeneratorQueue.Command.bound
#print axioms JsProof.Test262.AsyncGeneratorQueue.handled_bound
#print axioms JsProof.Test262.AsyncGeneratorQueue.resume_decreases
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tag
#print axioms JsProof.Test262.AsyncGeneratorQueue.Job
#print axioms JsProof.Test262.AsyncGeneratorQueue.Port
#print axioms JsProof.Test262.AsyncGeneratorQueue.Trace
#print axioms JsProof.Test262.AsyncGeneratorQueue.Actor
#print axioms JsProof.Test262.AsyncGeneratorQueue.Batch
#print axioms JsProof.Test262.AsyncGeneratorQueue.World
#print axioms JsProof.Test262.AsyncGeneratorQueue.Trace.assertion
#print axioms JsProof.Test262.AsyncGeneratorQueue.Trace.open
#print axioms JsProof.Test262.AsyncGeneratorQueue.Trace.resumed
#print axioms JsProof.Test262.AsyncGeneratorQueue.Trace.observe
#print axioms JsProof.Test262.AsyncGeneratorQueue.Trace.report
#print axioms JsProof.Test262.AsyncGeneratorQueue.Command.ops
#print axioms JsProof.Test262.AsyncGeneratorQueue.Command.next
#print axioms JsProof.Test262.AsyncGeneratorQueue.Step.submit
#print axioms JsProof.Test262.AsyncGeneratorQueue.release
#print axioms JsProof.Test262.AsyncGeneratorQueue.listeners
#print axioms JsProof.Test262.AsyncGeneratorQueue.submit
#print axioms JsProof.Test262.AsyncGeneratorQueue.Expectation.agrees
#print axioms JsProof.Test262.AsyncGeneratorQueue.Expectation.agrees_iff
#print axioms JsProof.Test262.AsyncGeneratorQueue.failed
#print axioms JsProof.Test262.AsyncGeneratorQueue.react
#print axioms JsProof.Test262.AsyncGeneratorQueue.deliver
#print axioms JsProof.Test262.AsyncGeneratorQueue.terminal
#print axioms JsProof.Test262.AsyncGeneratorQueue.advance
#print axioms JsProof.Test262.AsyncGeneratorQueue.Port.quiet
#print axioms JsProof.Test262.AsyncGeneratorQueue.verified
#print axioms JsProof.Test262.AsyncGeneratorQueue.Actor.accept
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.launch
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.engine
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.check
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.Passes
#print axioms JsProof.Test262.AsyncGeneratorQueue.Port.remaining
#print axioms JsProof.Test262.AsyncGeneratorQueue.expected
#print axioms JsProof.Test262.AsyncGeneratorQueue.Actor.transcript
#print axioms JsProof.Test262.AsyncGeneratorQueue.Port.credit
#print axioms JsProof.Test262.AsyncGeneratorQueue.Actor.credit
#print axioms JsProof.Test262.AsyncGeneratorQueue.Port.count
#print axioms JsProof.Test262.AsyncGeneratorQueue.Actor.score
#print axioms JsProof.Test262.AsyncGeneratorQueue.Started
#print axioms JsProof.Test262.AsyncGeneratorQueue.Move
#print axioms JsProof.Test262.AsyncGeneratorQueue.started
#print axioms JsProof.Test262.AsyncGeneratorQueue.delivered
#print axioms JsProof.Test262.AsyncGeneratorQueue.client_score
#print axioms JsProof.Test262.AsyncGeneratorQueue.continued
#print axioms JsProof.Test262.AsyncGeneratorQueue.failure_accounted
#print axioms JsProof.Test262.AsyncGeneratorQueue.client_delivery
#print axioms JsProof.Test262.AsyncGeneratorQueue.forwarded
#print axioms JsProof.Test262.AsyncGeneratorQueue.advanced
#print axioms JsProof.Test262.AsyncGeneratorQueue.Progress
#print axioms JsProof.Test262.AsyncGeneratorQueue.Progress.next
#print axioms JsProof.Test262.AsyncGeneratorQueue.history
#print axioms JsProof.Test262.AsyncGeneratorQueue.launched
#print axioms JsProof.Test262.AsyncGeneratorQueue.Accounting
#print axioms JsProof.Test262.AsyncGeneratorQueue.account
#print axioms JsProof.Test262.AsyncGeneratorQueue.verified_iff
#print axioms JsProof.Test262.AsyncGeneratorQueue.Success
#print axioms JsProof.Test262.AsyncGeneratorQueue.Accounting.success
#print axioms JsProof.Test262.AsyncGeneratorQueue.Success.accept
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.check_iff
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.refuted
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.unfinished
#print axioms JsProof.Test262.AsyncGeneratorQueue.Evidence
#print axioms JsProof.Test262.AsyncGeneratorQueue.Program.evidence
#print axioms JsProof.Test262.AsyncGeneratorQueue.Evidence.passes
#print axioms JsProof.Test262.AsyncGeneratorQueue.Evidence.unique
#print axioms JsProof.Test262.AsyncGeneratorQueue.Evidence.preserved
#print axioms JsProof.Test262.AsyncGeneratorQueue.Pass
#print axioms JsProof.Test262.AsyncGeneratorQueue.pass
#print axioms JsProof.Test262.AsyncGeneratorQueue.pass_iff
#print axioms JsProof.Test262.AsyncGeneratorQueue.Pass.evidence
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.read_pending
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.read_wrong
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.pending
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.wrong
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.suspended
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.reported
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.yield_asi
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.async_asi
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.throw_asi
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.after_yield
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.extra_statement
#print axioms JsProof.Test262.AsyncGeneratorQueue.Tests.missing_error
