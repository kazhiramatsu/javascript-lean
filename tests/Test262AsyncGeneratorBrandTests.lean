import Test262Reflexivity
import Test262AsyncGeneratorBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGeneratorBrand.Tests

private def read (src : String) : Option Program := do
  let .ok ts := lexAll src | none
  parse ts

private def good : Program := ⟨.symbol,⟨.close,.symbol,.type⟩,[]⟩
private def bad : Program := ⟨.symbol,⟨.close,.symbol,.range⟩,[]⟩

theorem good_source : read "async function* g() {}\nvar AsyncGeneratorPrototype = Object.getPrototypeOf(g).prototype;\nvar symbol = Symbol();\nvar testPromises = [AsyncGeneratorPrototype.return.call(symbol).then(function () {\n  throw new Test262Error(\"unexpected\" + \" success\");\n}, function (e) {\n  if (!(e instanceof TypeError)) {\n    throw new Test262Error(\"wrong \" + e);\n  }\n})]\nPromise.all(testPromises).then(() => {}).then($DONE, $DONE)" = some good := by kernel_rfl

theorem call_pass : good.Passes := good.check_iff.mp (by kernel_rfl)

theorem call_fails : ¬ bad.Passes :=
  wrong_constructor (before := []) (after := []) (c := bad.first) rfl rfl

theorem report :
    (bad.driver.run 4).map (fun s => (s.data.actor.reports,s.tasks.unhandled)) =
      some ([.testError 0],[]) := by kernel_rfl

theorem wrong_source : read "async function* g() {}\nvar AsyncGeneratorPrototype = Object.getPrototypeOf(g).prototype;\nvar symbol = Symbol();\nvar testPromises = [AsyncGeneratorPrototype.return.call(symbol).then(function () {\n  throw new Test262Error(\"unexpected\" + \" success\");\n}, function (e) {\n  if (!(e instanceof RangeError)) {\n    throw new Test262Error(\"wrong \" + e);\n  }\n})]\nPromise.all(testPromises).then(() => {}).then($DONE, $DONE)" = some bad := by kernel_rfl

theorem unbound : read "async function* g() {}\nvar AsyncGeneratorPrototype = Object.getPrototypeOf(g).prototype;\nvar symbol = Symbol();\nvar testPromises = [AsyncGeneratorPrototype.return.call(syncIterator).then(function () {\n  throw new Test262Error(\"unexpected\" + \" success\");\n}, function (e) {\n  if (!(e instanceof TypeError)) {\n    throw new Test262Error(\"wrong \" + e);\n  }\n})]\nPromise.all(testPromises).then(() => {}).then($DONE, $DONE)" = none := by kernel_rfl
theorem multiline : read "async function* g() {}\nvar AsyncGeneratorPrototype = Object.getPrototypeOf(g).prototype;\nvar symbol = Symbol();\nvar testPromises = [AsyncGeneratorPrototype.return.call(symbol).then(function () {\n  throw new Test262Error(\"unexpected\" + \" success\");\n}, function (e) {\n  if (!(e instanceof TypeError)) {\n    throw new Test262Error(\"wrong \" + e);\n  }\n})]\nPromise.all(testPromises).then(()\n=> {}).then($DONE, $DONE)" = none := by kernel_rfl
theorem real_generator : read "async function* g() {}\nvar AsyncGeneratorPrototype = Object.getPrototypeOf(g).prototype;\nvar symbol = Symbol();\nvar testPromises = [AsyncGeneratorPrototype.return.call(g()).then(function () {\n  throw new Test262Error(\"unexpected\" + \" success\");\n}, function (e) {\n  if (!(e instanceof TypeError)) {\n    throw new Test262Error(\"wrong \" + e);\n  }\n})]\nPromise.all(testPromises).then(() => {}).then($DONE, $DONE)" = none := by kernel_rfl

private def batch : Program :=
  ⟨.sync,⟨.next,.syncIterator,.error⟩,
    [⟨.close,.prototype,.type⟩,⟨.raise,.function,.type⟩,⟨.next,.prototype,.type⟩]⟩

theorem mixed : batch.Passes := batch.check_iff.mp (by kernel_rfl)

theorem ordered : (batch.driver.run 10).map (fun t => t.data.actor.values) =
    some [(0,Async.undef),(1,Async.undef),(2,Async.undef),(3,Async.undef)] := by kernel_rfl

end JsProof.Test262.AsyncGeneratorBrand.Tests

#print axioms JsProof.Test262.AsyncGeneratorBrand.Tokens
#print axioms JsProof.Test262.AsyncGeneratorBrand.Reader
#print axioms JsProof.Test262.AsyncGeneratorBrand.lexAll
#print axioms JsProof.Test262.AsyncGeneratorBrand.Setup
#print axioms JsProof.Test262.AsyncGeneratorBrand.Method
#print axioms JsProof.Test262.AsyncGeneratorBrand.Receiver
#print axioms JsProof.Test262.AsyncGeneratorBrand.Target
#print axioms JsProof.Test262.AsyncGeneratorBrand.Call
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.calls
#print axioms JsProof.Test262.AsyncGeneratorBrand.Receiver.bound
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.sameLine
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.endLine
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.setup
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.method
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.receiver
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.target
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.failure
#print axioms JsProof.Test262.AsyncGeneratorBrand.Read.call
#print axioms JsProof.Test262.AsyncGeneratorBrand.more
#print axioms JsProof.Test262.AsyncGeneratorBrand.parse
#print axioms JsProof.Test262.AsyncGeneratorBrand.name
#print axioms JsProof.Test262.AsyncGeneratorBrand.functionObject
#print axioms JsProof.Test262.AsyncGeneratorBrand.realm
#print axioms JsProof.Test262.AsyncGeneratorBrand.noCall
#print axioms JsProof.Test262.AsyncGeneratorBrand.member
#print axioms JsProof.Test262.AsyncGeneratorBrand.shared
#print axioms JsProof.Test262.AsyncGeneratorBrand.Method.property
#print axioms JsProof.Test262.AsyncGeneratorBrand.Method.functionId
#print axioms JsProof.Test262.AsyncGeneratorBrand.Method.dispatch
#print axioms JsProof.Test262.AsyncGeneratorBrand.shared_prototype
#print axioms JsProof.Test262.AsyncGeneratorBrand.dispatched
#print axioms JsProof.Test262.AsyncGeneratorBrand.errors
#print axioms JsProof.Test262.AsyncGeneratorBrand.Target.expectedPrototype
#print axioms JsProof.Test262.AsyncGeneratorBrand.Target.matches
#print axioms JsProof.Test262.AsyncGeneratorBrand.Target.accepts
#print axioms JsProof.Test262.AsyncGeneratorBrand.instance_test
#print axioms JsProof.Test262.AsyncGeneratorBrand.expected
#print axioms JsProof.Test262.AsyncGeneratorBrand.Phase
#print axioms JsProof.Test262.AsyncGeneratorBrand.Slots
#print axioms JsProof.Test262.AsyncGeneratorBrand.Layout
#print axioms JsProof.Test262.AsyncGeneratorBrand.Receiver.layout
#print axioms JsProof.Test262.AsyncGeneratorBrand.validate
#print axioms JsProof.Test262.AsyncGeneratorBrand.valid_iff
#print axioms JsProof.Test262.AsyncGeneratorBrand.incompatible
#print axioms JsProof.Test262.AsyncGeneratorBrand.inherited_without_slots
#print axioms JsProof.Test262.AsyncGeneratorBrand.empty_brand
#print axioms JsProof.Test262.AsyncGeneratorBrand.Site
#print axioms JsProof.Test262.AsyncGeneratorBrand.Ops
#print axioms JsProof.Test262.AsyncGeneratorBrand.Job
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tasks
#print axioms JsProof.Test262.AsyncGeneratorBrand.request
#print axioms JsProof.Test262.AsyncGeneratorBrand.child
#print axioms JsProof.Test262.AsyncGeneratorBrand.fault
#print axioms JsProof.Test262.AsyncGeneratorBrand.rejection
#print axioms JsProof.Test262.AsyncGeneratorBrand.Call.invoke
#print axioms JsProof.Test262.AsyncGeneratorBrand.Call.issues
#print axioms JsProof.Test262.AsyncGeneratorBrand.probe
#print axioms JsProof.Test262.AsyncGeneratorBrand.Call.Observed
#print axioms JsProof.Test262.AsyncGeneratorBrand.invokeAll
#print axioms JsProof.Test262.AsyncGeneratorBrand.rejectAll
#print axioms JsProof.Test262.AsyncGeneratorBrand.tests
#print axioms JsProof.Test262.AsyncGeneratorBrand.issued
#print axioms JsProof.Test262.AsyncGeneratorBrand.collect
#print axioms JsProof.Test262.AsyncGeneratorBrand.elements
#print axioms JsProof.Test262.AsyncGeneratorBrand.group
#print axioms JsProof.Test262.AsyncGeneratorBrand.hidden
#print axioms JsProof.Test262.AsyncGeneratorBrand.passed
#print axioms JsProof.Test262.AsyncGeneratorBrand.terminal
#print axioms JsProof.Test262.AsyncGeneratorBrand.array
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.attach
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.commands
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.commands_eq
#print axioms JsProof.Test262.AsyncGeneratorBrand.subscriptions
#print axioms JsProof.Test262.AsyncGeneratorBrand.tag
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.sites
#print axioms JsProof.Test262.AsyncGeneratorBrand.collecting
#print axioms JsProof.Test262.AsyncGeneratorBrand.inspecting
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.registered
#print axioms JsProof.Test262.AsyncGeneratorBrand.fail
#print axioms JsProof.Test262.AsyncGeneratorBrand.inspect
#print axioms JsProof.Test262.AsyncGeneratorBrand.handler
#print axioms JsProof.Test262.AsyncGeneratorBrand.Actor
#print axioms JsProof.Test262.AsyncGeneratorBrand.receive
#print axioms JsProof.Test262.AsyncGeneratorBrand.answer
#print axioms JsProof.Test262.AsyncGeneratorBrand.value
#print axioms JsProof.Test262.AsyncGeneratorBrand.react
#print axioms JsProof.Test262.AsyncGeneratorBrand.rejected
#print axioms JsProof.Test262.AsyncGeneratorBrand.last
#print axioms JsProof.Test262.AsyncGeneratorBrand.earlier
#print axioms JsProof.Test262.AsyncGeneratorBrand.extract
#print axioms JsProof.Test262.AsyncGeneratorBrand.covered
#print axioms JsProof.Test262.AsyncGeneratorBrand.extracted
#print axioms JsProof.Test262.AsyncGeneratorBrand.covered_order
#print axioms JsProof.Test262.AsyncGeneratorBrand.Log
#print axioms JsProof.Test262.AsyncGeneratorBrand.World
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.initial
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.advance
#print axioms JsProof.Test262.AsyncGeneratorBrand.verified
#print axioms JsProof.Test262.AsyncGeneratorBrand.checked
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.accept
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.driver
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.Passes
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.check
#print axioms JsProof.Test262.AsyncGeneratorBrand.observed
#print axioms JsProof.Test262.AsyncGeneratorBrand.checked_ok
#print axioms JsProof.Test262.AsyncGeneratorBrand.test_count
#print axioms JsProof.Test262.AsyncGeneratorBrand.element_count
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.count
#print axioms JsProof.Test262.AsyncGeneratorBrand.Completed
#print axioms JsProof.Test262.AsyncGeneratorBrand.completed
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.check_iff
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.refuted
#print axioms JsProof.Test262.AsyncGeneratorBrand.collectors
#print axioms JsProof.Test262.AsyncGeneratorBrand.stages
#print axioms JsProof.Test262.AsyncGeneratorBrand.outside_collectors
#print axioms JsProof.Test262.AsyncGeneratorBrand.later_element
#print axioms JsProof.Test262.AsyncGeneratorBrand.later_probe
#print axioms JsProof.Test262.AsyncGeneratorBrand.collectors_distinct
#print axioms JsProof.Test262.AsyncGeneratorBrand.stage_distinct
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.distinct
#print axioms JsProof.Test262.AsyncGeneratorBrand.site_distinct
#print axioms JsProof.Test262.AsyncGeneratorBrand.Completed.once
#print axioms JsProof.Test262.AsyncGeneratorBrand.already
#print axioms JsProof.Test262.AsyncGeneratorBrand.listened
#print axioms JsProof.Test262.AsyncGeneratorBrand.launch_step
#print axioms JsProof.Test262.AsyncGeneratorBrand.consecutive
#print axioms JsProof.Test262.AsyncGeneratorBrand.next_free
#print axioms JsProof.Test262.AsyncGeneratorBrand.first_later
#print axioms JsProof.Test262.AsyncGeneratorBrand.queued
#print axioms JsProof.Test262.AsyncGeneratorBrand.ready
#print axioms JsProof.Test262.AsyncGeneratorBrand.launched
#print axioms JsProof.Test262.AsyncGeneratorBrand.starts
#print axioms JsProof.Test262.AsyncGeneratorBrand.first_wave
#print axioms JsProof.Test262.AsyncGeneratorBrand.initial_rejections
#print axioms JsProof.Test262.AsyncGeneratorBrand.at_index
#print axioms JsProof.Test262.AsyncGeneratorBrand.called
#print axioms JsProof.Test262.AsyncGeneratorBrand.wrong_constructor
#print axioms JsProof.Test262.AsyncGeneratorBrand.distinct_requests
#print axioms JsProof.Test262.AsyncGeneratorBrand.Evidence
#print axioms JsProof.Test262.AsyncGeneratorBrand.Program.evidence
#print axioms JsProof.Test262.AsyncGeneratorBrand.Evidence.unique
#print axioms JsProof.Test262.AsyncGeneratorBrand.Evidence.preserved
#print axioms JsProof.Test262.AsyncGeneratorBrand.Pass
#print axioms JsProof.Test262.AsyncGeneratorBrand.pass
#print axioms JsProof.Test262.AsyncGeneratorBrand.pass_iff
#print axioms JsProof.Test262.AsyncGeneratorBrand.Pass.evidence
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.good_source
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.call_pass
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.call_fails
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.report
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.wrong_source
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.unbound
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.multiline
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.real_generator
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.mixed
#print axioms JsProof.Test262.AsyncGeneratorBrand.Tests.ordered
