import Test262Reflexivity
import Test262AsyncGeneratorGetter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGeneratorGetter.Tests

private def read (src : String) : Option Program := do
  let .ok ts := lexAll src | none
  parse ts

private def src_fresh := "var g = async function*() { throw new Test262Error(\"started\"); };\nvar it = g();\nlet brokenPromise = Promise.resolve(false);\nObject.defineProperty(brokenPromise, \"constructor\", {\n  get: function() { throw new Error(\"ctor\"); }\n});\nit.return(brokenPromise).then(() => {\n  throw new Test262Error(\"unexpected normal return\");\n}, err => {\n  assert.sameValue(err.message, \"ctor\");\n}).then($DONE, $DONE);\n"
private def src_wrong := "var g = async function*() { throw new Test262Error(\"started\"); };\nvar it = g();\nlet brokenPromise = Promise.resolve(false);\nObject.defineProperty(brokenPromise, \"constructor\", {\n  get: function() { throw new Error(\"ctor\"); }\n});\nit.return(brokenPromise).then(() => {\n  throw new Test262Error(\"unexpected normal return\");\n}, err => {\n  assert.sameValue(err.message, \"wrong\");\n}).then($DONE, $DONE);\n"
private def poison : Poison := ⟨.flag false,ascii "ctor"⟩
private def fresh : Program := ⟨poison,.unopened,ascii "ctor"⟩
private def wrong : Program := ⟨poison,.unopened,ascii "wrong"⟩
private def denied : Program := ⟨poison,.completed ⟨.undef,false⟩,ascii "ctor"⟩
private def wrongCatch : Program :=
  ⟨poison,.yielding (.flag true) (.flag false) ⟨.flag true,true⟩,ascii "ctor"⟩

theorem read_fresh : read src_fresh = some fresh := by kernel_rfl
theorem read_wrong : read src_wrong = some wrong := by kernel_rfl
theorem succeeds : fresh.Passes := fresh.check_iff.mp (by kernel_rfl)
theorem fails : ¬ wrong.Passes := Program.refuted (by kernel_rfl)
theorem stops_early : ¬ denied.Passes := Program.refuted (by kernel_rfl)
theorem observes_replacement : ¬ wrongCatch.Passes := Program.refuted (by kernel_rfl)

theorem reported :
    (wrong.run 2).map (fun s => (s.world.host.reports,s.world.verdict)) =
      some ([.testError 2],.assertion) := by kernel_rfl

theorem unobserved :
    (denied.run 2).map (fun s => (s.client.heap.extra,s.world.host.reports,
      s.world.tasks.unhandled,s.world.verdict)) = some ([],[],[3],.unhandled) := by kernel_rfl

theorem no_asi : read "var g = async function*() { throw new Test262Error(\"started\"); };\nvar it = g();\nlet brokenPromise = Promise.resolve(false);\nObject.defineProperty(brokenPromise, \"constructor\", {\n  get: function() { throw\nnew Error(\"ctor\"); }\n});\nit.return(brokenPromise).then(() => {\n  throw new Test262Error(\"unexpected normal return\");\n}, err => {\n  assert.sameValue(err.message, \"ctor\");\n}).then($DONE, $DONE);\n" = none := by kernel_rfl
theorem no_shadow : read "var g = async function*() { throw new Test262Error(\"started\"); };\nvar it = g();\nlet brokenPromise = Promise.resolve(false);\nObject.defineProperty(brokenPromise, \"then\", {\n  get: function() { throw new Error(\"ctor\"); }\n});\nit.return(brokenPromise).then(() => {\n  throw new Test262Error(\"unexpected normal return\");\n}, err => {\n  assert.sameValue(err.message, \"ctor\");\n}).then($DONE, $DONE);\n" = none := by kernel_rfl
theorem no_extra : read (src_fresh ++ "evil();") = none := by kernel_rfl

end JsProof.Test262.AsyncGeneratorGetter.Tests

#print axioms JsProof.Test262.AsyncGeneratorGetter.Tokens
#print axioms JsProof.Test262.AsyncGeneratorGetter.Reader
#print axioms JsProof.Test262.AsyncGeneratorGetter.lexAll
#print axioms JsProof.Test262.AsyncGeneratorGetter.Poison
#print axioms JsProof.Test262.AsyncGeneratorGetter.Expected
#print axioms JsProof.Test262.AsyncGeneratorGetter.Position
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program
#print axioms JsProof.Test262.AsyncGeneratorGetter.ascii
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.text
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.poison
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.generator
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.iterator
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.method
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.done
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.arrow
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.fields
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.message
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.reject
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.unopened
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.completed
#print axioms JsProof.Test262.AsyncGeneratorGetter.Read.yielding
#print axioms JsProof.Test262.AsyncGeneratorGetter.parse
#print axioms JsProof.Test262.AsyncGeneratorGetter.Access
#print axioms JsProof.Test262.AsyncGeneratorGetter.Store
#print axioms JsProof.Test262.AsyncGeneratorGetter.constructorKey
#print axioms JsProof.Test262.AsyncGeneratorGetter.messageKey
#print axioms JsProof.Test262.AsyncGeneratorGetter.native
#print axioms JsProof.Test262.AsyncGeneratorGetter.proto
#print axioms JsProof.Test262.AsyncGeneratorGetter.attributes
#print axioms JsProof.Test262.AsyncGeneratorGetter.initial
#print axioms JsProof.Test262.AsyncGeneratorGetter.shadow
#print axioms JsProof.Test262.AsyncGeneratorGetter.installed
#print axioms JsProof.Test262.AsyncGeneratorGetter.exception
#print axioms JsProof.Test262.AsyncGeneratorGetter.invoked
#print axioms JsProof.Test262.AsyncGeneratorGetter.getter
#print axioms JsProof.Test262.AsyncGeneratorGetter.hooks
#print axioms JsProof.Test262.AsyncGeneratorGetter.define
#print axioms JsProof.Test262.AsyncGeneratorGetter.read
#print axioms JsProof.Test262.AsyncGeneratorGetter.messageOf
#print axioms JsProof.Test262.AsyncGeneratorGetter.configure
#print axioms JsProof.Test262.AsyncGeneratorGetter.abrupt
#print axioms JsProof.Test262.AsyncGeneratorGetter.inspect
#print axioms JsProof.Test262.AsyncGeneratorGetter.inherited
#print axioms JsProof.Test262.AsyncGeneratorGetter.defined
#print axioms JsProof.Test262.AsyncGeneratorGetter.descriptor
#print axioms JsProof.Test262.AsyncGeneratorGetter.configured
#print axioms JsProof.Test262.AsyncGeneratorGetter.no_effect
#print axioms JsProof.Test262.AsyncGeneratorGetter.thrown
#print axioms JsProof.Test262.AsyncGeneratorGetter.raised
#print axioms JsProof.Test262.AsyncGeneratorGetter.message_read
#print axioms JsProof.Test262.AsyncGeneratorGetter.message_checked
#print axioms JsProof.Test262.AsyncGeneratorGetter.only_call
#print axioms JsProof.Test262.AsyncGeneratorGetter.Op
#print axioms JsProof.Test262.AsyncGeneratorGetter.Ops
#print axioms JsProof.Test262.AsyncGeneratorGetter.Op.act
#print axioms JsProof.Test262.AsyncGeneratorGetter.execute
#print axioms JsProof.Test262.AsyncGeneratorGetter.Op.segment
#print axioms JsProof.Test262.AsyncGeneratorGetter.executed
#print axioms JsProof.Test262.AsyncGeneratorGetter.pair
#print axioms JsProof.Test262.AsyncGeneratorGetter.marker
#print axioms JsProof.Test262.AsyncGeneratorGetter.terminal
#print axioms JsProof.Test262.AsyncGeneratorGetter.on
#print axioms JsProof.Test262.AsyncGeneratorGetter.deliver
#print axioms JsProof.Test262.AsyncGeneratorGetter.fulfil
#print axioms JsProof.Test262.AsyncGeneratorGetter.rejectWith
#print axioms JsProof.Test262.AsyncGeneratorGetter.object
#print axioms JsProof.Test262.AsyncGeneratorGetter.Output
#print axioms JsProof.Test262.AsyncGeneratorGetter.Test
#print axioms JsProof.Test262.AsyncGeneratorGetter.Client
#print axioms JsProof.Test262.AsyncGeneratorGetter.State
#print axioms JsProof.Test262.AsyncGeneratorGetter.Plan
#print axioms JsProof.Test262.AsyncGeneratorGetter.Test.ok
#print axioms JsProof.Test262.AsyncGeneratorGetter.passes
#print axioms JsProof.Test262.AsyncGeneratorGetter.observed
#print axioms JsProof.Test262.AsyncGeneratorGetter.Client.record
#print axioms JsProof.Test262.AsyncGeneratorGetter.assertions
#print axioms JsProof.Test262.AsyncGeneratorGetter.Client.failure
#print axioms JsProof.Test262.AsyncGeneratorGetter.Client.observe
#print axioms JsProof.Test262.AsyncGeneratorGetter.Output.tests
#print axioms JsProof.Test262.AsyncGeneratorGetter.Client.answer
#print axioms JsProof.Test262.AsyncGeneratorGetter.Client.checked
#print axioms JsProof.Test262.AsyncGeneratorGetter.Test.ok_iff
#print axioms JsProof.Test262.AsyncGeneratorGetter.passes_iff
#print axioms JsProof.Test262.AsyncGeneratorGetter.observed_all
#print axioms JsProof.Test262.AsyncGeneratorGetter.Position.broken
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.prepare
#print axioms JsProof.Test262.AsyncGeneratorGetter.close
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.begin
#print axioms JsProof.Test262.AsyncGeneratorGetter.enact
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.launch
#print axioms JsProof.Test262.AsyncGeneratorGetter.barrier
#print axioms JsProof.Test262.AsyncGeneratorGetter.recover
#print axioms JsProof.Test262.AsyncGeneratorGetter.completedRequest
#print axioms JsProof.Test262.AsyncGeneratorGetter.checkReject
#print axioms JsProof.Test262.AsyncGeneratorGetter.checkCatch
#print axioms JsProof.Test262.AsyncGeneratorGetter.dispatch
#print axioms JsProof.Test262.AsyncGeneratorGetter.decode
#print axioms JsProof.Test262.AsyncGeneratorGetter.handle
#print axioms JsProof.Test262.AsyncGeneratorGetter.pop
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.engine
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.run
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Passes
#print axioms JsProof.Test262.AsyncGeneratorGetter.enacted
#print axioms JsProof.Test262.AsyncGeneratorGetter.step_segment
#print axioms JsProof.Test262.AsyncGeneratorGetter.launch_segment
#print axioms JsProof.Test262.AsyncGeneratorGetter.launched
#print axioms JsProof.Test262.AsyncGeneratorGetter.job_promises
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution.effects
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution.once
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution.preserves
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution.unique
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution.threshold
#print axioms JsProof.Test262.AsyncGeneratorGetter.note
#print axioms JsProof.Test262.AsyncGeneratorGetter.note_nil
#print axioms JsProof.Test262.AsyncGeneratorGetter.note_head
#print axioms JsProof.Test262.AsyncGeneratorGetter.note_stop
#print axioms JsProof.Test262.AsyncGeneratorGetter.asserted
#print axioms JsProof.Test262.AsyncGeneratorGetter.stateOf
#print axioms JsProof.Test262.AsyncGeneratorGetter.checkedState
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.first
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.started
#print axioms JsProof.Test262.AsyncGeneratorGetter.reaction
#print axioms JsProof.Test262.AsyncGeneratorGetter.doneJob
#print axioms JsProof.Test262.AsyncGeneratorGetter.nextResult
#print axioms JsProof.Test262.AsyncGeneratorGetter.leap
#print axioms JsProof.Test262.AsyncGeneratorGetter.Path
#print axioms JsProof.Test262.AsyncGeneratorGetter.Path.join
#print axioms JsProof.Test262.AsyncGeneratorGetter.firstOutput
#print axioms JsProof.Test262.AsyncGeneratorGetter.firstExpected
#print axioms JsProof.Test262.AsyncGeneratorGetter.initial_ok
#print axioms JsProof.Test262.AsyncGeneratorGetter.blocked
#print axioms JsProof.Test262.AsyncGeneratorGetter.wake
#print axioms JsProof.Test262.AsyncGeneratorGetter.woke
#print axioms JsProof.Test262.AsyncGeneratorGetter.ready
#print axioms JsProof.Test262.AsyncGeneratorGetter.unblocked
#print axioms JsProof.Test262.AsyncGeneratorGetter.denied
#print axioms JsProof.Test262.AsyncGeneratorGetter.denied_step
#print axioms JsProof.Test262.AsyncGeneratorGetter.denied_run
#print axioms JsProof.Test262.AsyncGeneratorGetter.generatorYield
#print axioms JsProof.Test262.AsyncGeneratorGetter.returnRequest
#print axioms JsProof.Test262.AsyncGeneratorGetter.catchReturn
#print axioms JsProof.Test262.AsyncGeneratorGetter.assimilate
#print axioms JsProof.Test262.AsyncGeneratorGetter.forward
#print axioms JsProof.Test262.AsyncGeneratorGetter.rescued
#print axioms JsProof.Test262.AsyncGeneratorGetter.Table
#print axioms JsProof.Test262.AsyncGeneratorGetter.saved
#print axioms JsProof.Test262.AsyncGeneratorGetter.yielded
#print axioms JsProof.Test262.AsyncGeneratorGetter.catching
#print axioms JsProof.Test262.AsyncGeneratorGetter.returned
#print axioms JsProof.Test262.AsyncGeneratorGetter.attached
#print axioms JsProof.Test262.AsyncGeneratorGetter.recovered
#print axioms JsProof.Test262.AsyncGeneratorGetter.first_yield
#print axioms JsProof.Test262.AsyncGeneratorGetter.abrupt_lookup
#print axioms JsProof.Test262.AsyncGeneratorGetter.local_return
#print axioms JsProof.Test262.AsyncGeneratorGetter.dispatched
#print axioms JsProof.Test262.AsyncGeneratorGetter.forwarded
#print axioms JsProof.Test262.AsyncGeneratorGetter.active
#print axioms JsProof.Test262.AsyncGeneratorGetter.issued
#print axioms JsProof.Test262.AsyncGeneratorGetter.awakened
#print axioms JsProof.Test262.AsyncGeneratorGetter.issued_after
#print axioms JsProof.Test262.AsyncGeneratorGetter.late_path
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.program
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.early
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.target
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.input
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.probe
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.before
#print axioms JsProof.Test262.AsyncGeneratorGetter.caught_before_adoption
#print axioms JsProof.Test262.AsyncGeneratorGetter.return_before_forward
#print axioms JsProof.Test262.AsyncGeneratorGetter.Path.append
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.path
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.inspection
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.tests
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.decoded
#print axioms JsProof.Test262.AsyncGeneratorGetter.answer
#print axioms JsProof.Test262.AsyncGeneratorGetter.output
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.recording
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.actual
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.finishTests
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.processed
#print axioms JsProof.Test262.AsyncGeneratorGetter.committed
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.notified
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.committed
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.last
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.awaiting
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.endState
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.reported
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.request
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.fresh
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.caught
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.marked
#print axioms JsProof.Test262.AsyncGeneratorGetter.Way.prior
#print axioms JsProof.Test262.AsyncGeneratorGetter.Delivery
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.delivery
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.jobs
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.final
#print axioms JsProof.Test262.AsyncGeneratorGetter.Route.runs
#print axioms JsProof.Test262.AsyncGeneratorGetter.Delivery.read_all
#print axioms JsProof.Test262.AsyncGeneratorGetter.Position.way
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.route
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.eligible
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.submitted
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.check
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.jobs
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Post
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.total
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.Execution.post
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.cost
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.count
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.budget
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.verdict
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.check_iff
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.refuted
#print axioms JsProof.Test262.AsyncGeneratorGetter.Position.ExpectedResult
#print axioms JsProof.Test262.AsyncGeneratorGetter.sameText
#print axioms JsProof.Test262.AsyncGeneratorGetter.result_ok
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.iff
#print axioms JsProof.Test262.AsyncGeneratorGetter.Evidence
#print axioms JsProof.Test262.AsyncGeneratorGetter.Program.evidence
#print axioms JsProof.Test262.AsyncGeneratorGetter.Pass
#print axioms JsProof.Test262.AsyncGeneratorGetter.pass
#print axioms JsProof.Test262.AsyncGeneratorGetter.pass_iff
#print axioms JsProof.Test262.AsyncGeneratorGetter.Pass.evidence
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.read_fresh
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.read_wrong
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.succeeds
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.fails
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.stops_early
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.observes_replacement
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.reported
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.unobserved
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.no_asi
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.no_shadow
#print axioms JsProof.Test262.AsyncGeneratorGetter.Tests.no_extra
