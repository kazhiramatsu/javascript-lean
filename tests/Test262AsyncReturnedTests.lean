import Test262Reflexivity
import Test262AsyncReturned

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReturned.Tests

private def verdict (src : String) : Option Bool := do
  let .ok ts := lexAll src | none
  let p ← parse ts
  return p.check

private def src_wrongBrand := "\nlet count = 0;\n\n\nclass C {\n  async #method(x) {\n    return async function() { return x; };\n  }\n  async method(x) {\n    return this.#method(x);\n  }\n}\n// Stores a reference `asyncFn` for case evaluation\nlet c = new C();\nlet asyncFn = c.method.bind(C);\n\nasyncFn(1).then(retFn => {\n  count++;\n  return retFn();\n}).then(result => {\n  assert.sameValue(result, 1);\n  assert.sameValue(count, 1);\n}).then($DONE, $DONE);\n"
theorem wrongBrand : verdict src_wrongBrand = some false := by kernel_rfl

private def src_wrongCount := "\nlet count = 0;\n\n\nvar asyncFn = async function asyncFn(x) {\n  let a = arguments;\n    return async () => a === arguments;\n};\n\nasyncFn().then(retFn => {\n  count++;\n  return retFn();\n}).then(result => {\n  assert.sameValue(result, true);\n  assert.sameValue(count, 2);\n}).then($DONE, $DONE);\n"
theorem wrongCount : verdict src_wrongCount = some false := by kernel_rfl

private def readsInner (src : String) : Bool := Id.run do
  let .ok ts := lexAll src | return false
  let some (_,[]) := Read.inner ts | return false
  return true

theorem new_target : readsInner "return async () => new.target;}" = true := by kernel_rfl
theorem returned_line : readsInner "return\nasync () => x;}" = false := by kernel_rfl
theorem async_line : readsInner "return async\n() => x;}" = false := by kernel_rfl
theorem arrow_line : readsInner "return async ()/*\n*/=> x;}" = false := by kernel_rfl
theorem function_line :
    readsInner "return async function() {return\nx;};}" = false := by kernel_rfl

end JsProof.Test262.AsyncReturned.Tests

#print axioms JsProof.Test262.AsyncReturned.Tokens
#print axioms JsProof.Test262.AsyncReturned.Reader
#print axioms JsProof.Test262.AsyncReturned.lexAll
#print axioms JsProof.Test262.AsyncReturned.Head
#print axioms JsProof.Test262.AsyncReturned.Receiver
#print axioms JsProof.Test262.AsyncReturned.Projection
#print axioms JsProof.Test262.AsyncReturned.Body
#print axioms JsProof.Test262.AsyncReturned.Program
#print axioms JsProof.Test262.AsyncReturned.Head.hidden
#print axioms JsProof.Test262.AsyncReturned.Receiver.id
#print axioms JsProof.Test262.AsyncReturned.brand
#print axioms JsProof.Test262.AsyncReturned.Head.allowed
#print axioms JsProof.Test262.AsyncReturned.Program.arg
#print axioms JsProof.Test262.AsyncReturned.Read.sameLine
#print axioms JsProof.Test262.AsyncReturned.Read.terminator
#print axioms JsProof.Test262.AsyncReturned.Read.projection
#print axioms JsProof.Test262.AsyncReturned.Read.inner
#print axioms JsProof.Test262.AsyncReturned.Read.body
#print axioms JsProof.Test262.AsyncReturned.Read.methodName
#print axioms JsProof.Test262.AsyncReturned.Read.wrapper
#print axioms JsProof.Test262.AsyncReturned.Read.receiver
#print axioms JsProof.Test262.AsyncReturned.Read.klass
#print axioms JsProof.Test262.AsyncReturned.Read.head
#print axioms JsProof.Test262.AsyncReturned.Read.actual
#print axioms JsProof.Test262.AsyncReturned.Read.comparison
#print axioms JsProof.Test262.AsyncReturned.parse
#print axioms JsProof.Test262.AsyncReturned.methodKey
#print axioms JsProof.Test262.AsyncReturned.hiddenKey
#print axioms JsProof.Test262.AsyncReturned.prototypeKey
#print axioms JsProof.Test262.AsyncReturned.readMethod
#print axioms JsProof.Test262.AsyncReturned.classHeap
#print axioms JsProof.Test262.AsyncReturned.privateAddress
#print axioms JsProof.Test262.AsyncReturned.prepare
#print axioms JsProof.Test262.AsyncReturned.privateBody
#print axioms JsProof.Test262.AsyncReturned.access
#print axioms JsProof.Test262.AsyncReturned.objectLiteral
#print axioms JsProof.Test262.AsyncReturned.Head.dispatch
#print axioms JsProof.Test262.AsyncReturned.Head.dispatched
#print axioms JsProof.Test262.AsyncReturned.access_missing
#print axioms JsProof.Test262.AsyncReturned.accessible
#print axioms JsProof.Test262.AsyncReturned.Frame
#print axioms JsProof.Test262.AsyncReturned.Frame.x
#print axioms JsProof.Test262.AsyncReturned.Body.local
#print axioms JsProof.Test262.AsyncReturned.Body.invoke
#print axioms JsProof.Test262.AsyncReturned.Body.result
#print axioms JsProof.Test262.AsyncReturned.Body.receiver
#print axioms JsProof.Test262.AsyncReturned.Body.argument_identity
#print axioms JsProof.Test262.AsyncReturned.Body.returned
#print axioms JsProof.Test262.AsyncReturned.Closure
#print axioms JsProof.Test262.AsyncReturned.Closure.invoke
#print axioms JsProof.Test262.AsyncReturned.Closure.outcome
#print axioms JsProof.Test262.AsyncReturned.Seed
#print axioms JsProof.Test262.AsyncReturned.Client
#print axioms JsProof.Test262.AsyncReturned.Program.makeFrame
#print axioms JsProof.Test262.AsyncReturned.Program.factory
#print axioms JsProof.Test262.AsyncReturned.Program.closure
#print axioms JsProof.Test262.AsyncReturned.Program.selected
#print axioms JsProof.Test262.AsyncReturned.Program.created
#print axioms JsProof.Test262.AsyncReturned.Program.retained
#print axioms JsProof.Test262.AsyncReturned.Program.returned
#print axioms JsProof.Test262.AsyncReturned.Seed.hidden
#print axioms JsProof.Test262.AsyncReturned.Seed.implementation
#print axioms JsProof.Test262.AsyncReturned.Seed.firstId
#print axioms JsProof.Test262.AsyncReturned.Seed.time
#print axioms JsProof.Test262.AsyncReturned.functionValue
#print axioms JsProof.Test262.AsyncReturned.functionResult
#print axioms JsProof.Test262.AsyncReturned.brandFailure
#print axioms JsProof.Test262.AsyncReturned.Seed.initial
#print axioms JsProof.Test262.AsyncReturned.Seed.begin
#print axioms JsProof.Test262.AsyncReturned.continuation
#print axioms JsProof.Test262.AsyncReturned.notify
#print axioms JsProof.Test262.AsyncReturned.links
#print axioms JsProof.Test262.AsyncReturned.State
#print axioms JsProof.Test262.AsyncReturned.Seed.launch
#print axioms JsProof.Test262.AsyncReturned.State.withWorld
#print axioms JsProof.Test262.AsyncReturned.State.apply
#print axioms JsProof.Test262.AsyncReturned.State.enter
#print axioms JsProof.Test262.AsyncReturned.State.returnPromise
#print axioms JsProof.Test262.AsyncReturned.State.call
#print axioms JsProof.Test262.AsyncReturned.incremented
#print axioms JsProof.Test262.AsyncReturned.Verdict
#print axioms JsProof.Test262.AsyncReturned.Client.judge
#print axioms JsProof.Test262.AsyncReturned.observe
#print axioms JsProof.Test262.AsyncReturned.State.record
#print axioms JsProof.Test262.AsyncReturned.Action
#print axioms JsProof.Test262.AsyncReturned.Client.decode
#print axioms JsProof.Test262.AsyncReturned.perform
#print axioms JsProof.Test262.AsyncReturned.Client.handle
#print axioms JsProof.Test262.AsyncReturned.pop
#print axioms JsProof.Test262.AsyncReturned.Client.engine
#print axioms JsProof.Test262.AsyncReturned.checked_value
#print axioms JsProof.Test262.AsyncReturned.begin_segment
#print axioms JsProof.Test262.AsyncReturned.launch_segment
#print axioms JsProof.Test262.AsyncReturned.entered_segment
#print axioms JsProof.Test262.AsyncReturned.call_segment
#print axioms JsProof.Test262.AsyncReturned.verdict_segment
#print axioms JsProof.Test262.AsyncReturned.record_segment
#print axioms JsProof.Test262.AsyncReturned.action_segment
#print axioms JsProof.Test262.AsyncReturned.job_segment
#print axioms JsProof.Test262.AsyncReturned.Client.Execution
#print axioms JsProof.Test262.AsyncReturned.Client.unique
#print axioms JsProof.Test262.AsyncReturned.job_effects
#print axioms JsProof.Test262.AsyncReturned.job_promises
#print axioms JsProof.Test262.AsyncReturned.settled
#print axioms JsProof.Test262.AsyncReturned.fifo
#print axioms JsProof.Test262.AsyncReturned.Client.Execution.effects
#print axioms JsProof.Test262.AsyncReturned.Client.Execution.atMostOnce
#print axioms JsProof.Test262.AsyncReturned.Client.Execution.host_events
#print axioms JsProof.Test262.AsyncReturned.Step
#print axioms JsProof.Test262.AsyncReturned.Step.join
#print axioms JsProof.Test262.AsyncReturned.stateOf
#print axioms JsProof.Test262.AsyncReturned.state_of
#print axioms JsProof.Test262.AsyncReturned.Seed.ready
#print axioms JsProof.Test262.AsyncReturned.Seed.launched
#print axioms JsProof.Test262.AsyncReturned.State.native
#print axioms JsProof.Test262.AsyncReturned.Adoption
#print axioms JsProof.Test262.AsyncReturned.Adoption.dispatch
#print axioms JsProof.Test262.AsyncReturned.Adoption.resolve
#print axioms JsProof.Test262.AsyncReturned.Adoption.sent
#print axioms JsProof.Test262.AsyncReturned.Adoption.delivered
#print axioms JsProof.Test262.AsyncReturned.Adoption.Valid
#print axioms JsProof.Test262.AsyncReturned.Adoption.Valid.join
#print axioms JsProof.Test262.AsyncReturned.reaction
#print axioms JsProof.Test262.AsyncReturned.wrapper
#print axioms JsProof.Test262.AsyncReturned.callbackAdoption
#print axioms JsProof.Test262.AsyncReturned.target
#print axioms JsProof.Test262.AsyncReturned.entryJob
#print axioms JsProof.Test262.AsyncReturned.secondJob
#print axioms JsProof.Test262.AsyncReturned.Verdict.outcome
#print axioms JsProof.Test262.AsyncReturned.terminalJob
#print axioms JsProof.Test262.AsyncReturned.make
#print axioms JsProof.Test262.AsyncReturned.site
#print axioms JsProof.Test262.AsyncReturned.through_wrapper
#print axioms JsProof.Test262.AsyncReturned.wrapper_suspended
#print axioms JsProof.Test262.AsyncReturned.waiting
#print axioms JsProof.Test262.AsyncReturned.action_at
#print axioms JsProof.Test262.AsyncReturned.decoded
#print axioms JsProof.Test262.AsyncReturned.Table
#print axioms JsProof.Test262.AsyncReturned.awaitTag
#print axioms JsProof.Test262.AsyncReturned.queued
#print axioms JsProof.Test262.AsyncReturned.prevClaims
#print axioms JsProof.Test262.AsyncReturned.snapshot
#print axioms JsProof.Test262.AsyncReturned.ready
#print axioms JsProof.Test262.AsyncReturned.recorded_site
#print axioms JsProof.Test262.AsyncReturned.called
#print axioms JsProof.Test262.AsyncReturned.invocation
#print axioms JsProof.Test262.AsyncReturned.result
#print axioms JsProof.Test262.AsyncReturned.callTable
#print axioms JsProof.Test262.AsyncReturned.firstClaims
#print axioms JsProof.Test262.AsyncReturned.beforeAdoption
#print axioms JsProof.Test262.AsyncReturned.after_call
#print axioms JsProof.Test262.AsyncReturned.pending
#print axioms JsProof.Test262.AsyncReturned.adoption
#print axioms JsProof.Test262.AsyncReturned.forwardedTable
#print axioms JsProof.Test262.AsyncReturned.forwardedClaims
#print axioms JsProof.Test262.AsyncReturned.readyForCheck
#print axioms JsProof.Test262.AsyncReturned.after_adoption
#print axioms JsProof.Test262.AsyncReturned.checked
#print axioms JsProof.Test262.AsyncReturned.decoded_check
#print axioms JsProof.Test262.AsyncReturned.compared
#print axioms JsProof.Test262.AsyncReturned.awaiting_host
#print axioms JsProof.Test262.AsyncReturned.Verdict.answer
#print axioms JsProof.Test262.AsyncReturned.Verdict.events
#print axioms JsProof.Test262.AsyncReturned.Verdict.status
#print axioms JsProof.Test262.AsyncReturned.complete
#print axioms JsProof.Test262.AsyncReturned.reported
#print axioms JsProof.Test262.AsyncReturned.settledAll
#print axioms JsProof.Test262.AsyncReturned.settled_all
#print axioms JsProof.Test262.AsyncReturned.Delivery
#print axioms JsProof.Test262.AsyncReturned.terminal
#print axioms JsProof.Test262.AsyncReturned.failedAt
#print axioms JsProof.Test262.AsyncReturned.failedFirst
#print axioms JsProof.Test262.AsyncReturned.failedSecond
#print axioms JsProof.Test262.AsyncReturned.failedEnd
#print axioms JsProof.Test262.AsyncReturned.rejected
#print axioms JsProof.Test262.AsyncReturned.Denied
#print axioms JsProof.Test262.AsyncReturned.denied_first
#print axioms JsProof.Test262.AsyncReturned.denied_second
#print axioms JsProof.Test262.AsyncReturned.denied_report
#print axioms JsProof.Test262.AsyncReturned.denied
#print axioms JsProof.Test262.AsyncReturned.wrong_brand
#print axioms JsProof.Test262.AsyncReturned.remaining
#print axioms JsProof.Test262.AsyncReturned.history
#print axioms JsProof.Test262.AsyncReturned.follow
#print axioms JsProof.Test262.AsyncReturned.exact_history
#print axioms JsProof.Test262.AsyncReturned.Client.Execution.budget
#print axioms JsProof.Test262.AsyncReturned.Client.Execution.replay
#print axioms JsProof.Test262.AsyncReturned.history_length
#print axioms JsProof.Test262.AsyncReturned.Program.route
#print axioms JsProof.Test262.AsyncReturned.Program.value
#print axioms JsProof.Test262.AsyncReturned.Program.decision
#print axioms JsProof.Test262.AsyncReturned.Program.jobs
#print axioms JsProof.Test262.AsyncReturned.Program.Post
#print axioms JsProof.Test262.AsyncReturned.Program.Execution
#print axioms JsProof.Test262.AsyncReturned.Program.total
#print axioms JsProof.Test262.AsyncReturned.Program.time
#print axioms JsProof.Test262.AsyncReturned.Program.postcondition
#print axioms JsProof.Test262.AsyncReturned.Program.budget
#print axioms JsProof.Test262.AsyncReturned.Program.Passes
#print axioms JsProof.Test262.AsyncReturned.Program.check
#print axioms JsProof.Test262.AsyncReturned.Program.verdict
#print axioms JsProof.Test262.AsyncReturned.Program.check_iff
#print axioms JsProof.Test262.AsyncReturned.judged
#print axioms JsProof.Test262.AsyncReturned.Program.iff
#print axioms JsProof.Test262.AsyncReturned.Evidence
#print axioms JsProof.Test262.AsyncReturned.Program.evidence
#print axioms JsProof.Test262.AsyncReturned.Program.refuted
#print axioms JsProof.Test262.AsyncReturned.Pass
#print axioms JsProof.Test262.AsyncReturned.pass
#print axioms JsProof.Test262.AsyncReturned.pass_iff
#print axioms JsProof.Test262.AsyncReturned.Pass.evidence
#print axioms JsProof.Test262.AsyncReturned.Tests.wrongBrand
#print axioms JsProof.Test262.AsyncReturned.Tests.wrongCount
#print axioms JsProof.Test262.AsyncReturned.Tests.new_target
#print axioms JsProof.Test262.AsyncReturned.Tests.returned_line
#print axioms JsProof.Test262.AsyncReturned.Tests.async_line
#print axioms JsProof.Test262.AsyncReturned.Tests.arrow_line
#print axioms JsProof.Test262.AsyncReturned.Tests.function_line
