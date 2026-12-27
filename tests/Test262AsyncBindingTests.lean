import Test262Reflexivity
import Test262AsyncBinding
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncBinding.Tests

private def read (src : String) : Option Program := do
  let .ok tokens := lexAll src | none
  parse tokens

private def status (src : String) (helpers : Bool := false) (fuel : Nat := 2) :
    Option Async.Verdict := do
  let p ← read src
  let (m,t) ← p.run helpers fuel
  return verdict m t

private def declaration := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem declaration_case : status declaration = some .complete := by kernel_rfl

private def before_request := "var callCount = 0; var hits = 0; async function* f([x = ++hits]) { assert.sameValue(hits,1); assert.sameValue(x,1); callCount += 1; } f([]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem before_request_case : status before_request = some .complete := by kernel_rfl

private def named := "var callCount = 0; var f; f = async function* h([...x]) { assert.compareArray(x,[7]); callCount += 1; }; f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem named_case : status named = some .complete := by kernel_rfl

private def instance_method := "var callCount = 0; class C { async *#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return this.#m; } } new C().m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem instance_method_case : status instance_method = some .complete := by kernel_rfl

private def static_method := "var callCount = 0; class C { static async *#m([x]) { assert.sameValue(x,7); callCount += 1; } static get m() { return this.#m; } } C.m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem static_method_case : status static_method = some .complete := by kernel_rfl

private def rest_property := "var callCount = 0; var hits = 0; async function* f({...x} = { get v() { hits++; return 2; } }) { assert.sameValue(hits,1); verifyProperty(x, \"v\", { enumerable: true, writable: true, configurable: true, value: 2 }); callCount += 1; } f().next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem rest_property_case : status rest_property true = some .complete := by kernel_rfl

private def missing_helper := "var callCount = 0; var hits = 0; async function* f({...x} = { get v() { hits++; return 2; } }) { assert.sameValue(hits,1); verifyProperty(x, \"v\", { enumerable: true, writable: true, configurable: true, value: 2 }); callCount += 1; } f().next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem missing_helper_case : status missing_helper = none := by kernel_rfl

private def early_error := "var callCount = 0; async function* f([[x]]) { callCount += 1; } f([null]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem early_error_case : status early_error = some .abrupt := by kernel_rfl

private def body_error := "var callCount = 0; async function* f([x]) { assert.sameValue(missing,1); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem body_error_case : status body_error = some .failure := by kernel_rfl

private def counter_mismatch := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 2); }).then($DONE,$DONE);"

theorem counter_mismatch_case : status counter_mismatch = some .assertion := by kernel_rfl

private def bad_value := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([8]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem bad_value_case : status bad_value = none := by kernel_rfl

private def named_reference := "var callCount = 0; var f; f = async function* h([x]) { assert.throws(ReferenceError, function(){h;}); callCount += 1; }; f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem named_reference_case : status named_reference = none := by kernel_rfl

private def observer_local := "var callCount = 0; async function* f([x]) { callCount += 1; } f([7]).next().then(() => { assert.sameValue(x, 7); }).then($DONE,$DONE);"

theorem observer_local_case : status observer_local = none := by kernel_rfl

private def realm_0 := "var callCount = 0; async function* f([x]) { assert.throws(ReferenceError, function(){isPrimitive;}); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem realm_0_case : read realm_0 = none := by kernel_rfl

private def realm_1 := "var callCount = 0; async function* f([x]) { assert.throws(ReferenceError, function(){formatSimpleValue;}); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem realm_1_case : read realm_1 = none := by kernel_rfl

private def realm_2 := "var callCount = 0; async function* f([x]) { assert.throws(ReferenceError, function(){isNegativeZero;}); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem realm_2_case : read realm_2 = none := by kernel_rfl

private def realm_3 := "var callCount = 0; async function* f([x]) { assert.throws(ReferenceError, function(){verifyPrimordialProperty;}); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem realm_3_case : read realm_3 = none := by kernel_rfl

private def realm_4 := "var callCount = 0; async function* f([x]) { assert.throws(ReferenceError, function(){__consolePrintHandle__;}); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem realm_4_case : read realm_4 = none := by kernel_rfl

private def wrong_owner := "var callCount = 0; class C { async *#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return this.#m; } } new D().m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_owner_case : read wrong_owner = none := by kernel_rfl

private def wrong_brand := "var callCount = 0; class C { async *#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return this.#other; } } new C().m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_brand_case : read wrong_brand = none := by kernel_rfl

private def wrong_placement := "var callCount = 0; class C { static async *#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return this.#m; } } C.m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_placement_case : read wrong_placement = none := by kernel_rfl

private def wrong_receiver := "var callCount = 0; class C { async *#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return this.#m; } } C.m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_receiver_case : read wrong_receiver = none := by kernel_rfl

private def wrong_async := "var callCount = 0; async\nfunction* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_async_case : read wrong_async = none := by kernel_rfl

private def wrong_star := "var callCount = 0; class C { async\n*#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return this.#m; } } new C().m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_star_case : read wrong_star = none := by kernel_rfl

private def return_asi := "var callCount = 0; class C { async *#m([x]) { assert.sameValue(x,7); callCount += 1; } get m() { return\nthis.#m; } } new C().m([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem return_asi_case : read return_asi = none := by kernel_rfl

private def synchronous := "var callCount = 0; function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem synchronous_case : read synchronous = none := by kernel_rfl

private def non_generator := "var callCount = 0; async function f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem non_generator_case : read non_generator = none := by kernel_rfl

private def missing_next := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem missing_next_case : read missing_next = none := by kernel_rfl

private def missing_done := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); });"

theorem missing_done_case : read missing_done = none := by kernel_rfl

private def duplicate_done := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE); $DONE();"

theorem duplicate_done_case : read duplicate_done = none := by kernel_rfl

private def wrong_arrow := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(()\n=> { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem wrong_arrow_case : read wrong_arrow = none := by kernel_rfl

private def shortened_chain := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE);"

theorem shortened_chain_case : read shortened_chain = none := by kernel_rfl

private def smuggled := "var callCount = 0; async function* f([x]) { assert.sameValue(x,7); callCount += 1; } f([7]);other().next().then(() => { assert.sameValue(callCount, 1); }).then($DONE,$DONE);"

theorem smuggled_case : read smuggled = none := by kernel_rfl

private def prefixCounts (src : String) : Option (Option Destructuring.Value ×
    Option Destructuring.Value × Option Destructuring.Value × Nat) := do
  let p ← read src
  let some (.ok (),ready) := p.start | none
  let current ← first false p ready
  return (Destructuring.global ready "hits",Destructuring.global ready "callCount",
    Destructuring.global current.data "callCount",current.tasks.queue.length)

theorem synchronous_prefix : prefixCounts before_request =
    some (some (.num 1),some (.num 0),some (.num 1),1) := by kernel_rfl

theorem one_job_short : status declaration false 1 = none := by kernel_rfl
theorem extra_fuel : status declaration false 11 = some .complete := by kernel_rfl
theorem no_request_after_error : status early_error false 0 = some .abrupt := by kernel_rfl

end JsProof.Test262.AsyncBinding.Tests

#print axioms JsProof.Test262.AsyncBinding.Tokens
#print axioms JsProof.Test262.AsyncBinding.lexAll
#print axioms JsProof.Test262.AsyncBinding.Program
#print axioms JsProof.Test262.AsyncBinding.Head
#print axioms JsProof.Test262.AsyncBinding.method
#print axioms JsProof.Test262.AsyncBinding.assigned
#print axioms JsProof.Test262.AsyncBinding.callee
#print axioms JsProof.Test262.AsyncBinding.observer
#print axioms JsProof.Test262.AsyncBinding.parse
#print axioms JsProof.Test262.AsyncBinding.params
#print axioms JsProof.Test262.AsyncBinding.create
#print axioms JsProof.Test262.AsyncBinding.Program.start
#print axioms JsProof.Test262.AsyncBinding.Tag
#print axioms JsProof.Test262.AsyncBinding.Main
#print axioms JsProof.Test262.AsyncBinding.World
#print axioms JsProof.Test262.AsyncBinding.response
#print axioms JsProof.Test262.AsyncBinding.scheduled
#print axioms JsProof.Test262.AsyncBinding.afterBody
#print axioms JsProof.Test262.AsyncBinding.first
#print axioms JsProof.Test262.AsyncBinding.World.settle
#print axioms JsProof.Test262.AsyncBinding.success
#print axioms JsProof.Test262.AsyncBinding.failure
#print axioms JsProof.Test262.AsyncBinding.observe
#print axioms JsProof.Test262.AsyncBinding.handle
#print axioms JsProof.Test262.AsyncBinding.pop
#print axioms JsProof.Test262.AsyncBinding.engine
#print axioms JsProof.Test262.AsyncBinding.Program.run
#print axioms JsProof.Test262.AsyncBinding.World.observed
#print axioms JsProof.Test262.AsyncBinding.verdict
#print axioms JsProof.Test262.AsyncBinding.approved
#print axioms JsProof.Test262.AsyncBinding.Program.check
#print axioms JsProof.Test262.AsyncBinding.ResultOfNext
#print axioms JsProof.Test262.AsyncBinding.queued
#print axioms JsProof.Test262.AsyncBinding.registered
#print axioms JsProof.Test262.AsyncBinding.launched
#print axioms JsProof.Test262.AsyncBinding.observed
#print axioms JsProof.Test262.AsyncBinding.reported
#print axioms JsProof.Test262.AsyncBinding.history
#print axioms JsProof.Test262.AsyncBinding.requested
#print axioms JsProof.Test262.AsyncBinding.synchronous_failure
#print axioms JsProof.Test262.AsyncBinding.resume
#print axioms JsProof.Test262.AsyncBinding.resumed
#print axioms JsProof.Test262.AsyncBinding.compare_step
#print axioms JsProof.Test262.AsyncBinding.two_reactions
#print axioms JsProof.Test262.AsyncBinding.queue_at_compare
#print axioms JsProof.Test262.AsyncBinding.final_state
#print axioms JsProof.Test262.AsyncBinding.enough_jobs
#print axioms JsProof.Test262.AsyncBinding.rejected
#print axioms JsProof.Test262.AsyncBinding.missing
#print axioms JsProof.Test262.AsyncBinding.wrong
#print axioms JsProof.Test262.AsyncBinding.counter_match
#print axioms JsProof.Test262.AsyncBinding.body_iff
#print axioms JsProof.Test262.AsyncBinding.Execution
#print axioms JsProof.Test262.AsyncBinding.Program.Passes
#print axioms JsProof.Test262.AsyncBinding.Execution.unique
#print axioms JsProof.Test262.AsyncBinding.Execution.replay
#print axioms JsProof.Test262.AsyncBinding.Program.checked
#print axioms JsProof.Test262.AsyncBinding.checked_iff
#print axioms JsProof.Test262.AsyncBinding.Program.refute
#print axioms JsProof.Test262.AsyncBinding.Setup
#print axioms JsProof.Test262.AsyncBinding.required
#print axioms JsProof.Test262.AsyncBinding.setup
#print axioms JsProof.Test262.AsyncBinding.Execution.effects
#print axioms JsProof.Test262.AsyncBinding.last_test
#print axioms JsProof.Test262.AsyncBinding.CounterStep
#print axioms JsProof.Test262.AsyncBinding.committed
#print axioms JsProof.Test262.AsyncBinding.Execution.increment
#print axioms JsProof.Test262.AsyncBinding.Pass
#print axioms JsProof.Test262.AsyncBinding.pass
#print axioms JsProof.Test262.AsyncBinding.Pass.effects
#print axioms JsProof.Test262.AsyncBinding.Tests.declaration_case
#print axioms JsProof.Test262.AsyncBinding.Tests.before_request_case
#print axioms JsProof.Test262.AsyncBinding.Tests.named_case
#print axioms JsProof.Test262.AsyncBinding.Tests.instance_method_case
#print axioms JsProof.Test262.AsyncBinding.Tests.static_method_case
#print axioms JsProof.Test262.AsyncBinding.Tests.rest_property_case
#print axioms JsProof.Test262.AsyncBinding.Tests.missing_helper_case
#print axioms JsProof.Test262.AsyncBinding.Tests.early_error_case
#print axioms JsProof.Test262.AsyncBinding.Tests.body_error_case
#print axioms JsProof.Test262.AsyncBinding.Tests.counter_mismatch_case
#print axioms JsProof.Test262.AsyncBinding.Tests.bad_value_case
#print axioms JsProof.Test262.AsyncBinding.Tests.named_reference_case
#print axioms JsProof.Test262.AsyncBinding.Tests.observer_local_case
#print axioms JsProof.Test262.AsyncBinding.Tests.realm_0_case
#print axioms JsProof.Test262.AsyncBinding.Tests.realm_1_case
#print axioms JsProof.Test262.AsyncBinding.Tests.realm_2_case
#print axioms JsProof.Test262.AsyncBinding.Tests.realm_3_case
#print axioms JsProof.Test262.AsyncBinding.Tests.realm_4_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_owner_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_brand_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_placement_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_receiver_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_async_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_star_case
#print axioms JsProof.Test262.AsyncBinding.Tests.return_asi_case
#print axioms JsProof.Test262.AsyncBinding.Tests.synchronous_case
#print axioms JsProof.Test262.AsyncBinding.Tests.non_generator_case
#print axioms JsProof.Test262.AsyncBinding.Tests.missing_next_case
#print axioms JsProof.Test262.AsyncBinding.Tests.missing_done_case
#print axioms JsProof.Test262.AsyncBinding.Tests.duplicate_done_case
#print axioms JsProof.Test262.AsyncBinding.Tests.wrong_arrow_case
#print axioms JsProof.Test262.AsyncBinding.Tests.shortened_chain_case
#print axioms JsProof.Test262.AsyncBinding.Tests.smuggled_case
#print axioms JsProof.Test262.AsyncBinding.Tests.synchronous_prefix
#print axioms JsProof.Test262.AsyncBinding.Tests.one_job_short
#print axioms JsProof.Test262.AsyncBinding.Tests.extra_fuel
#print axioms JsProof.Test262.AsyncBinding.Tests.no_request_after_error
