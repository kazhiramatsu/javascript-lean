import Test262Reflexivity
import Test262AsyncForBinding
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForBinding.Tests

private def read (src : String) : Option Program := do
  let .ok tokens := lexAll src | none
  parse tokens

private def status (src : String) (helpers : Bool := false) (budget : Nat := 8) :
    Option (Bool × Async.Verdict) := do
  let p ← read src
  let t ← p.run helpers budget
  return (t.valid p,t.core.verdict)

private def turns (p : Program) (helpers : Bool) (s : World) (now : Nat) :
    Nat → Option (List Nat)
  | 0 => if s.core.tasks.queue.isEmpty then some [] else none
  | n+1 => do
    if s.core.tasks.queue.isEmpty then return []
    let t ← (engine p helpers).step s
    let tail ← turns p helpers t (now+1) n
    return List.replicate (t.checks-s.checks) (now+1) ++ tail

private def clock (src : String) (helpers : Bool) : Option (List Nat) := do
  let p ← read src
  turns p helpers (← launch p) 0 8

private def direct := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem direct_case : status direct false 8 = some (true,.complete) := by kernel_rfl
theorem direct_jobs : clock direct false = some [2,5,6] := by kernel_rfl

private def delegated := "var iterCount = 0; var asyncIter = (async function*() { yield* [[7]]; })(); async function fn() { for await (const [x] of asyncIter) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem delegated_case : status delegated false 8 = some (true,.complete) := by kernel_rfl
theorem delegated_jobs : clock delegated false = some [3,7,8] := by kernel_rfl

private def generator := "var iterCount = 0; async function* gen() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } gen().next().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem generator_case : status generator false 8 = some (true,.complete) := by kernel_rfl
theorem generator_jobs : clock generator false = some [2,5,6] := by kernel_rfl

private def identity := "var iterCount = 0; var inner = {}; async function fn() { for await (var {value} of [{ value: inner }]) { assert.sameValue(value,inner); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem identity_case : status identity false 8 = some (true,.complete) := by kernel_rfl
theorem identity_jobs : clock identity false = some [2,5,6] := by kernel_rfl

private def getter_copy := "var iterCount = 0; var hits = 0; var asyncIter = (async function*() { yield* [{ get v() { hits++; return 2; } }]; })(); async function* gen() { for await (const {...rest} of asyncIter) { assert.sameValue(hits,1); assert.sameValue(rest.v,2); verifyProperty(rest, \"v\", { enumerable: true, writable: true, configurable: true, value: 2 }); assert.sameValue(rest.v,undefined); iterCount += 1; } } gen().next().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem getter_copy_case : status getter_copy true 8 = some (true,.complete) := by kernel_rfl
theorem getter_copy_jobs : clock getter_copy true = some [3,3,3,3,7,8] := by kernel_rfl

private def direct_rejection := "var iterCount = 0; var hits = 0; var iter = {}; iter[Symbol.iterator] = function() { return { next() { return { value: undefined, done: false }; }, return() { hits += 1; return {}; } }; }; async function fn() { for await (const [x = (function() { throw new Test262Error(); })()] of [iter]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem direct_rejection_case : status direct_rejection false 8 = some (true,.complete) := by kernel_rfl
theorem direct_rejection_jobs : clock direct_rejection false = some [4,4,4,5] := by kernel_rfl

private def delegate_rejection := "var iterCount = 0; var hits = 0; var iter = {}; iter[Symbol.iterator] = function() { return { next() { return { value: undefined, done: false }; }, return() { hits += 1; return {}; } }; }; var asyncIter = (async function*() { yield* [iter]; })(); async function* gen() { for await (const [x = (function() { throw new Test262Error(); })()] of asyncIter) { return; } } gen().next().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem delegate_rejection_case : status delegate_rejection false 8 = some (true,.complete) := by kernel_rfl
theorem delegate_rejection_jobs : clock delegate_rejection false = some [7,7,7,8] := by kernel_rfl

private def throw_beats_invalid_return := "var iterCount = 0; var hits = 0; var iter = {}; iter[Symbol.iterator] = function() { return { next() { return { value: undefined, done: false }; }, return() { return null; } }; }; async function fn() { for await (const [x = (function() { throw new Test262Error(); })()] of [iter]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem throw_beats_invalid_return_case : status throw_beats_invalid_return false 8 = some (true,.complete) := by kernel_rfl
theorem throw_beats_invalid_return_jobs : clock throw_beats_invalid_return false = some [4,4,5] := by kernel_rfl

private def getter_rejection := "var iterCount = 0; var hits = 0; async function fn() { for await (let {x} of [{ get x() { hits++; throw new Test262Error(); } }]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem getter_rejection_case : status getter_rejection false 8 = some (true,.complete) := by kernel_rfl
theorem getter_rejection_jobs : clock getter_rejection false = some [4,4,4,5] := by kernel_rfl

private def delegate_getter_rejection := "var iterCount = 0; var hits = 0; var asyncIter = (async function*() { yield* [{ get x() { hits++; throw new Test262Error(); } }]; })(); async function fn() { for await (let {x} of asyncIter) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem delegate_getter_rejection_case : status delegate_getter_rejection false 8 = some (true,.complete) := by kernel_rfl
theorem delegate_getter_rejection_jobs : clock delegate_getter_rejection false = some [7,7,7,8] := by kernel_rfl

private def body_rejection := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(missing,7); iterCount += 1; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, ReferenceError); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem body_rejection_case : status body_rejection false 8 = some (true,.complete) := by kernel_rfl
theorem body_rejection_jobs : clock body_rejection false = some [4,4,5] := by kernel_rfl

private def tdz := "var iterCount = 0; async function fn() { for await (let [x = x] of [[]]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, ReferenceError);  }).then($DONE,$DONE);"

theorem tdz_case : status tdz false 8 = some (true,.complete) := by kernel_rfl
theorem tdz_jobs : clock tdz false = some [4,5] := by kernel_rfl

private def var_binding := "var iterCount = 0; async function fn() { for await (var [x = x] of [[]]) { assert.sameValue(x,undefined); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem var_binding_case : status var_binding false 8 = some (true,.complete) := by kernel_rfl
theorem var_binding_jobs : clock var_binding false = some [2,5,6] := by kernel_rfl

private def direct_return := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { return; } } fn().then(() => assert.sameValue(iterCount,0),$DONE).then($DONE,$DONE);"

theorem direct_return_case : status direct_return false 8 = some (true,.complete) := by kernel_rfl
theorem direct_return_jobs : clock direct_return false = some [4,5] := by kernel_rfl

private def delegated_return := "var iterCount = 0; var asyncIter = (async function*() { yield* [[7]]; })(); async function* gen() { for await (const [x] of asyncIter) { return; } } gen().next().then(() => assert.sameValue(iterCount,0),$DONE).then($DONE,$DONE);"

theorem delegated_return_case : status delegated_return false 8 = some (true,.complete) := by kernel_rfl
theorem delegated_return_jobs : clock delegated_return false = some [7,8] := by kernel_rfl

private def return_closes := "var iterCount = 0; var hits = 0; var iter = {}; iter[Symbol.iterator] = function() { return { next() { return { value: undefined, done: false }; }, return() { hits += 1; return {}; } }; }; async function fn() { for await (const [x] of [iter]) { return; } } fn().then(() => assert.sameValue(iterCount,0),$DONE).then($DONE,$DONE);"

theorem return_closes_case : status return_closes false 8 = some (true,.complete) := by kernel_rfl
theorem return_closes_jobs : clock return_closes false = some [4,5] := by kernel_rfl

private def separate_reference := "var iterCount = 0; var a = {}; async function fn() { for await (const [x] of [[{}]]) { assert.notSameValue(x,a); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem separate_reference_case : status separate_reference false 8 = some (true,.complete) := by kernel_rfl
theorem separate_reference_jobs : clock separate_reference false = some [2,5,6] := by kernel_rfl

private def missing_helper := "var iterCount = 0; var hits = 0; var asyncIter = (async function*() { yield* [{ get v() { hits++; return 2; } }]; })(); async function* gen() { for await (const {...rest} of asyncIter) { assert.sameValue(hits,1); assert.sameValue(rest.v,2); verifyProperty(rest, \"v\", { enumerable: true, writable: true, configurable: true, value: 2 }); assert.sameValue(rest.v,undefined); iterCount += 1; } } gen().next().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem missing_helper_case : status missing_helper false 8 = none := by kernel_rfl

private def wrong_count := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,2),$DONE).then($DONE,$DONE);"

theorem wrong_count_case : status wrong_count false 8 = some (false,.assertion) := by kernel_rfl

private def wrong_constructor := "var iterCount = 0; var hits = 0; async function fn() { for await (let {x} of [{ get x() { hits++; throw new Test262Error(); } }]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, TypeError); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem wrong_constructor_case : status wrong_constructor false 8 = some (false,.assertion) := by kernel_rfl

private def wrong_observation := "var iterCount = 0; var hits = 0; async function fn() { for await (let {x} of [{ get x() { hits++; throw new Test262Error(); } }]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,0); }).then($DONE,$DONE);"

theorem wrong_observation_case : status wrong_observation false 8 = none := by kernel_rfl

private def unexpected_return := "var iterCount = 0; var hits = 0; var iter = {}; iter[Symbol.iterator] = function() { return { next() { return { value: undefined, done: false }; }, return() { hits += 1; return {}; } }; }; async function fn() { for await (const [x] of [iter]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem unexpected_return_case : status unexpected_return false 8 = some (false,.failure) := by kernel_rfl

private def unexpected_rejection := "var iterCount = 0; var hits = 0; async function fn() { for await (let {x} of [{ get x() { hits++; throw new Test262Error(); } }]) { return; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem unexpected_rejection_case : status unexpected_rejection false 8 = some (false,.duplicate) := by kernel_rfl

private def nonzero_return_counter := "var iterCount = 0; var hits = 0; async function fn() { for await (const [x = ++iterCount] of [[]]) { return; } } fn().then(() => assert.sameValue(iterCount,0),$DONE).then($DONE,$DONE);"

theorem nonzero_return_counter_case : status nonzero_return_counter false 8 = none := by kernel_rfl

private def then_getter := "var iterCount = 0; async function fn() { for await (const {} of [{ get then() { throw new Test262Error(); } }]) { iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem then_getter_case : status then_getter false 8 = none := by kernel_rfl

private def then_value := "var iterCount = 0; async function fn() { for await (const {} of [{then: 2}]) { iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem then_value_case : status then_value false 8 = none := by kernel_rfl

private def other_key := "var iterCount = 0; async function fn() { for await (const {} of [{thenx: 2}]) { iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem other_key_case : status other_key false 8 = some (true,.complete) := by kernel_rfl

private def captured := "var iterCount = 0; var o = { get x() { return y; } }; async function fn() { for await (const {y = 7,x} of [o]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem captured_case : status captured false 8 = none := by kernel_rfl

private def helper_shadow := "var iterCount = 0; function helper() { return x; } async function fn() { for await (const [x, y = helper()] of [[7]]) { assert.sameValue(y,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem helper_shadow_case : status helper_shadow false 8 = none := by kernel_rfl

private def observer_locals := "var iterCount = 0; var hits = 0; async function fn() { for await (let {x} of [{ get x() { hits++; throw new Test262Error(); } }]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(x,1); }).then($DONE,$DONE);"

theorem observer_locals_case : status observer_locals false 8 = none := by kernel_rfl

private def overwrites_binding := "var iterCount = 0; var x = 9; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem overwrites_binding_case : status overwrites_binding false 8 = none := by kernel_rfl

private def duplicate_increment := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { iterCount += 1; iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem duplicate_increment_case : status duplicate_increment false 8 = none := by kernel_rfl

private def too_short := "var iterCount = 0; var asyncIter = (async function*() { yield* [[7]]; })(); async function fn() { for await (const [x] of asyncIter) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem too_short_case : status too_short false 7 = none := by kernel_rfl

private def too_short_abrupt := "var iterCount = 0; var hits = 0; var iter = {}; iter[Symbol.iterator] = function() { return { next() { return { value: undefined, done: false }; }, return() { hits += 1; return {}; } }; }; async function fn() { for await (const [x = (function() { throw new Test262Error(); })()] of [iter]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem too_short_abrupt_case : status too_short_abrupt false 4 = none := by kernel_rfl

private def longer := "var iterCount = 0; var asyncIter = (async function*() { yield* [[7]]; })(); async function fn() { for await (const [x] of asyncIter) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem longer_case : status longer false 12 = some (true,.complete) := by kernel_rfl

private def line_break := "var iterCount = 0; async\nfunction fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem line_break_case : read line_break = none := by kernel_rfl

private def line_break_yield := "var iterCount = 0; var asyncIter = (async function*() { yield\n* [[7]]; })(); async function fn() { for await (const [x] of asyncIter) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem line_break_yield_case : read line_break_yield = none := by kernel_rfl

private def line_break_throw := "var iterCount = 0; var hits = 0; async function fn() { for await (let {x} of [{ get x() { hits++; throw\nnew Test262Error(); } }]) { return; } } fn().then(_ => { throw new Test262Error(\"expected rejection\"); }, ({ constructor }) => { assert.sameValue(constructor, Test262Error); assert.sameValue(hits,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE);"

theorem line_break_throw_case : read line_break_throw = none := by kernel_rfl

private def line_break_arrow := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(()\n=> assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem line_break_arrow_case : read line_break_arrow = none := by kernel_rfl

private def missing_next := "var iterCount = 0; async function* gen() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } gen().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem missing_next_case : read missing_next = none := by kernel_rfl

private def repeat_next := "var iterCount = 0; async function* gen() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } gen().next().next().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem repeat_next_case : read repeat_next = none := by kernel_rfl

private def missing_done := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE);"

theorem missing_done_case : read missing_done = none := by kernel_rfl

private def second_done := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);$DONE();"

theorem second_done_case : read second_done = none := by kernel_rfl

private def empty := "var iterCount = 0; async function fn() { for await (const [x] of []) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem empty_case : read empty = none := by kernel_rfl

private def extra_input := "var iterCount = 0; async function fn() { for await (const [x] of [[7],[8]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem extra_input_case : read extra_input = none := by kernel_rfl

private def other_iterable := "var iterCount = 0; async function fn() { for await (const [x] of items) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem other_iterable_case : read other_iterable = none := by kernel_rfl

private def wrong_delegate := "var iterCount = 0; var asyncIter = (async function*() { yield* [[7]]; })(); async function fn() { for await (const [x] of other) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem wrong_delegate_case : read wrong_delegate = none := by kernel_rfl

private def shadow_iterator := "var iterCount = 0; var asyncIter = (async function*() { yield* [[7]]; })(); async function fn() { for await (let [asyncIter] of asyncIter) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem shadow_iterator_case : read shadow_iterator = none := by kernel_rfl

private def shadow_count := "var iterCount = 0; async function fn() { for await (let [iterCount] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem shadow_count_case : read shadow_count = none := by kernel_rfl

private def duplicate_binding := "var iterCount = 0; async function fn() { for await (const [x,x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem duplicate_binding_case : read duplicate_binding = none := by kernel_rfl

private def realm := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.throws(ReferenceError, function() { verifyProperty; }); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem realm_case : read realm = none := by kernel_rfl

private def mutation := "delete Array.prototype[Symbol.iterator]; var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem mutation_case : read mutation = none := by kernel_rfl

private def yield_body := "var iterCount = 0; async function* gen() { for await (const [x] of [[7]]) { yield 1; iterCount += 1; } } gen().next().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem yield_body_case : read yield_body = none := by kernel_rfl

private def extra_statement := "var iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } fn().then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);1;"

theorem extra_statement_case : read extra_statement = none := by kernel_rfl

theorem wrong_count_refuted {p : Program} (parsed : read wrong_count = some p) :
    ¬ p.Passes false := by
  have evidence := wrong_count_case
  unfold status at evidence
  rw [parsed] at evidence
  change (p.run false 8 >>= fun s => some (s.valid p,s.core.verdict)) = _ at evidence
  obtain ⟨t,run,out⟩ := Async.bind_some evidence
  have bad : t.valid p = false := congrArg Prod.fst (Option.some.inj out)
  exact Program.refute run (fun ok => by rw [ok.1] at bad; cases bad)

end JsProof.Test262.AsyncForBinding.Tests

#print axioms JsProof.Test262.AsyncForBinding.Tokens
#print axioms JsProof.Test262.AsyncForBinding.lexAll
#print axioms JsProof.Test262.AsyncForBinding.Program
#print axioms JsProof.Test262.AsyncForBinding.shorthand
#print axioms JsProof.Test262.AsyncForBinding.setup
#print axioms JsProof.Test262.AsyncForBinding.singleton
#print axioms JsProof.Test262.AsyncForBinding.delegation
#print axioms JsProof.Test262.AsyncForBinding.consumer
#print axioms JsProof.Test262.AsyncForBinding.increments
#print axioms JsProof.Test262.AsyncForBinding.loopBody
#print axioms JsProof.Test262.AsyncForBinding.call
#print axioms JsProof.Test262.AsyncForBinding.compareGlobal
#print axioms JsProof.Test262.AsyncForBinding.observer
#print axioms JsProof.Test262.AsyncForBinding.parse
#print axioms JsProof.Test262.AsyncForBinding.plain
#print axioms JsProof.Test262.AsyncForBinding.headScope
#print axioms JsProof.Test262.AsyncForBinding.payload
#print axioms JsProof.Test262.AsyncForBinding.extract
#print axioms JsProof.Test262.AsyncForBinding.supply
#print axioms JsProof.Test262.AsyncForBinding.Input
#print axioms JsProof.Test262.AsyncForBinding.initial
#print axioms JsProof.Test262.AsyncForBinding.carrier
#print axioms JsProof.Test262.AsyncForBinding.protocol
#print axioms JsProof.Test262.AsyncForBinding.binding
#print axioms JsProof.Test262.AsyncForBinding.Exit
#print axioms JsProof.Test262.AsyncForBinding.fault
#print axioms JsProof.Test262.AsyncForBinding.matchesExit
#print axioms JsProof.Test262.AsyncForBinding.outside
#print axioms JsProof.Test262.AsyncForBinding.after
#print axioms JsProof.Test262.AsyncForBinding.Stage
#print axioms JsProof.Test262.AsyncForBinding.World
#print axioms JsProof.Test262.AsyncForBinding.World.withCore
#print axioms JsProof.Test262.AsyncForBinding.World.checks
#print axioms JsProof.Test262.AsyncForBinding.World.valid
#print axioms JsProof.Test262.AsyncForBinding.launch
#print axioms JsProof.Test262.AsyncForBinding.advance
#print axioms JsProof.Test262.AsyncForBinding.bindInput
#print axioms JsProof.Test262.AsyncForBinding.delivered
#print axioms JsProof.Test262.AsyncForBinding.countsAgree
#print axioms JsProof.Test262.AsyncForBinding.inspect
#print axioms JsProof.Test262.AsyncForBinding.Job
#print axioms JsProof.Test262.AsyncForBinding.acceptItem
#print axioms JsProof.Test262.AsyncForBinding.receive
#print axioms JsProof.Test262.AsyncForBinding.handle
#print axioms JsProof.Test262.AsyncForBinding.pop
#print axioms JsProof.Test262.AsyncForBinding.engine
#print axioms JsProof.Test262.AsyncForBinding.Program.run
#print axioms JsProof.Test262.AsyncForBinding.Program.check
#print axioms JsProof.Test262.AsyncForBinding.forwarded
#print axioms JsProof.Test262.AsyncForBinding.forward_irrelevant
#print axioms JsProof.Test262.AsyncForBinding.Delta
#print axioms JsProof.Test262.AsyncForBinding.Delta.withCore
#print axioms JsProof.Test262.AsyncForBinding.Delta.inspected
#print axioms JsProof.Test262.AsyncForBinding.Delta.binding
#print axioms JsProof.Test262.AsyncForBinding.Delta.accepted
#print axioms JsProof.Test262.AsyncForBinding.Delta.received
#print axioms JsProof.Test262.AsyncForBinding.handled
#print axioms JsProof.Test262.AsyncForBinding.Delta.input
#print axioms JsProof.Test262.AsyncForBinding.Delta.observed_frame
#print axioms JsProof.Test262.AsyncForBinding.Step
#print axioms JsProof.Test262.AsyncForBinding.Quiet
#print axioms JsProof.Test262.AsyncForBinding.Step.effects
#print axioms JsProof.Test262.AsyncForBinding.Step.input
#print axioms JsProof.Test262.AsyncForBinding.Quiet.frame
#print axioms JsProof.Test262.AsyncForBinding.Quiet.attach
#print axioms JsProof.Test262.AsyncForBinding.first_change
#print axioms JsProof.Test262.AsyncForBinding.quiet_tail
#print axioms JsProof.Test262.AsyncForBinding.BindStep
#print axioms JsProof.Test262.AsyncForBinding.InspectStep
#print axioms JsProof.Test262.AsyncForBinding.Ordered
#print axioms JsProof.Test262.AsyncForBinding.ordered
#print axioms JsProof.Test262.AsyncForBinding.advance_throw
#print axioms JsProof.Test262.AsyncForBinding.advance_return
#print axioms JsProof.Test262.AsyncForBinding.advance_count
#print axioms JsProof.Test262.AsyncForBinding.advance_frame
#print axioms JsProof.Test262.AsyncForBinding.Delta.segment
#print axioms JsProof.Test262.AsyncForBinding.job_effects
#print axioms JsProof.Test262.AsyncForBinding.job_promises
#print axioms JsProof.Test262.AsyncForBinding.subscribers
#print axioms JsProof.Test262.AsyncForBinding.launch_at
#print axioms JsProof.Test262.AsyncForBinding.all_effects
#print axioms JsProof.Test262.AsyncForBinding.fetched_one
#print axioms JsProof.Test262.AsyncForBinding.host_events
#print axioms JsProof.Test262.AsyncForBinding.payload_origin
#print axioms JsProof.Test262.AsyncForBinding.Supplied
#print axioms JsProof.Test262.AsyncForBinding.source_input
#print axioms JsProof.Test262.AsyncForBinding.supplied
#print axioms JsProof.Test262.AsyncForBinding.Applied
#print axioms JsProof.Test262.AsyncForBinding.scope_safe
#print axioms JsProof.Test262.AsyncForBinding.applies_iff
#print axioms JsProof.Test262.AsyncForBinding.witnessed
#print axioms JsProof.Test262.AsyncForBinding.asserted
#print axioms JsProof.Test262.AsyncForBinding.read_global
#print axioms JsProof.Test262.AsyncForBinding.compared
#print axioms JsProof.Test262.AsyncForBinding.recorded
#print axioms JsProof.Test262.AsyncForBinding.Retained
#print axioms JsProof.Test262.AsyncForBinding.retains
#print axioms JsProof.Test262.AsyncForBinding.seen_after
#print axioms JsProof.Test262.AsyncForBinding.Accepted
#print axioms JsProof.Test262.AsyncForBinding.Execution
#print axioms JsProof.Test262.AsyncForBinding.Program.Passes
#print axioms JsProof.Test262.AsyncForBinding.Program.sound
#print axioms JsProof.Test262.AsyncForBinding.Program.checked
#print axioms JsProof.Test262.AsyncForBinding.Execution.deterministic
#print axioms JsProof.Test262.AsyncForBinding.Program.refute
#print axioms JsProof.Test262.AsyncForBinding.Execution.replay
#print axioms JsProof.Test262.AsyncForBinding.Ordered.binding
#print axioms JsProof.Test262.AsyncForBinding.Ordered.rejected
#print axioms JsProof.Test262.AsyncForBinding.Ordered.returned
#print axioms JsProof.Test262.AsyncForBinding.Ordered.counted
#print axioms JsProof.Test262.AsyncForBinding.Post
#print axioms JsProof.Test262.AsyncForBinding.Execution.effects
#print axioms JsProof.Test262.AsyncForBinding.Program.postcondition
#print axioms JsProof.Test262.AsyncForBinding.Pass
#print axioms JsProof.Test262.AsyncForBinding.pass
#print axioms JsProof.Test262.AsyncForBinding.Pass.effects
#print axioms JsProof.Test262.AsyncForBinding.Tests.direct_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.direct_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegated_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegated_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.generator_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.generator_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.identity_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.identity_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.getter_copy_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.getter_copy_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.direct_rejection_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.direct_rejection_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegate_rejection_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegate_rejection_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.throw_beats_invalid_return_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.throw_beats_invalid_return_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.getter_rejection_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.getter_rejection_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegate_getter_rejection_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegate_getter_rejection_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.body_rejection_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.body_rejection_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.tdz_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.tdz_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.var_binding_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.var_binding_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.direct_return_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.direct_return_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegated_return_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.delegated_return_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.return_closes_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.return_closes_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.separate_reference_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.separate_reference_jobs
#print axioms JsProof.Test262.AsyncForBinding.Tests.missing_helper_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.wrong_count_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.wrong_constructor_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.wrong_observation_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.unexpected_return_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.unexpected_rejection_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.nonzero_return_counter_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.then_getter_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.then_value_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.other_key_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.captured_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.helper_shadow_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.observer_locals_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.overwrites_binding_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.duplicate_increment_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.too_short_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.too_short_abrupt_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.longer_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.line_break_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.line_break_yield_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.line_break_throw_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.line_break_arrow_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.missing_next_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.repeat_next_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.missing_done_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.second_done_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.empty_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.extra_input_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.other_iterable_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.wrong_delegate_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.shadow_iterator_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.shadow_count_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.duplicate_binding_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.realm_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.mutation_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.yield_body_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.extra_statement_case
#print axioms JsProof.Test262.AsyncForBinding.Tests.wrong_count_refuted
