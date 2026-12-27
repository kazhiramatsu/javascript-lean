import Test262Reflexivity
import Test262AsyncForWritePromise
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForWrite.Tests


private def read (src : String) : Option Program := do
  let .ok tokens := lexAll src | none
  parse tokens

private def accepts (src : String) (strict helpers : Bool) : Bool :=
  (read src).any (fun p => p.check strict helpers)

private def turns (p : Program) (strict helpers : Bool) (s : World) (now : Nat) :
    Nat → Option (List Nat)
  | 0 => if s.core.tasks.queue.isEmpty then some [] else none
  | n+1 => do
    if s.core.tasks.queue.isEmpty then return []
    let t ← (engine strict helpers p).step s
    let tail ← turns p strict helpers t (now+1) n
    return List.replicate (t.checks-s.checks) (now+1) ++ tail

private def clock (src : String) (strict helpers : Bool) : Option (List Nat) := do
  let p ← read src
  turns p strict helpers (← launch strict helpers p) 0 6

private def globalAfter (src : String) (strict helpers : Bool) (x : String) :
    Option Destructuring.Value := do
  let p ← read src
  let t ← p.run strict helpers 6
  let .observed _ _ final := t.stage | none
  Destructuring.global final x

private def resultAfter (src : String) (strict helpers : Bool) : Option String := do
  let p ← read src
  let t ← p.run strict helpers 6
  match t.core.tasks.lookup 0 with
  | some (.settled (.fulfilled (.scalar .undef))) => return "unit"
  | some (.settled (.fulfilled (.object id))) =>
    guard (t.core.result id = some ⟨Async.undef,true⟩)
    return "done"
  | some (.settled (.rejected reason)) =>
    match t.core.fault reason with
    | some .referenceError => return "ReferenceError"
    | some .typeError => return "TypeError"
    | some .testError => return "Test262Error"
    | _ => none
  | _ => none

private def written := "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);"

theorem written_case : accepts written true false = true := by kernel_rfl
theorem written_jobs : clock written true false = some [2,5,5,6] := by kernel_rfl
theorem written_reply : resultAfter written true false = some "unit" := by kernel_rfl
theorem written_after_x : globalAfter written true false "x" = some (.num 7) := by kernel_rfl

private def sloppy_free := "let iterCount = 0; async function fn() { for await ([unresolvable] of [[3]]) { assert.sameValue(unresolvable,3); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem sloppy_free_case : accepts sloppy_free false false = true := by kernel_rfl
theorem sloppy_free_jobs : clock sloppy_free false false = some [2,5,6] := by kernel_rfl
theorem sloppy_free_reply : resultAfter sloppy_free false false = some "unit" := by kernel_rfl
theorem sloppy_free_after_unresolvable : globalAfter sloppy_free false false "unresolvable" = some (.num 3) := by kernel_rfl

private def strict_free := "let iterCount = 0; async function* fn() { for await ([unresolvable] of [[3]]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(iterCount,0); assert.sameValue(constructor,ReferenceError); }).then($DONE,$DONE);"

theorem strict_free_case : accepts strict_free true false = true := by kernel_rfl
theorem strict_free_jobs : clock strict_free true false = some [4,4,5] := by kernel_rfl
theorem strict_free_reply : resultAfter strict_free true false = some "ReferenceError" := by kernel_rfl

private def earlier_write := "let x = 0; const c = 3; let iterCount = 0; async function* fn() { for await ([x,c] of [[5,6]]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(x,5); assert.sameValue(c,3); assert.sameValue(iterCount,0); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

theorem earlier_write_case : accepts earlier_write true false = true := by kernel_rfl
theorem earlier_write_jobs : clock earlier_write true false = some [4,4,4,4,5] := by kernel_rfl
theorem earlier_write_reply : resultAfter earlier_write true false = some "TypeError" := by kernel_rfl
theorem earlier_write_after_x : globalAfter earlier_write true false "x" = some (.num 5) := by kernel_rfl
theorem earlier_write_after_c : globalAfter earlier_write true false "c" = some (.num 3) := by kernel_rfl

private def slot := "let arguments = 9; let iterCount = 0; async function fn() { for await ([arguments] of [[8]]) { assert.sameValue(arguments,8); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem slot_case : accepts slot false false = true := by kernel_rfl
theorem slot_jobs : clock slot false false = some [2,5,6] := by kernel_rfl
theorem slot_reply : resultAfter slot false false = some "unit" := by kernel_rfl
theorem slot_after_arguments : globalAfter slot false false "arguments" = some (.num 9) := by kernel_rfl

private def symbol_copy := "let s = Symbol(); let rest; let iterCount = 0; async function* fn() { for await ({...rest} of [s]) { assert(rest instanceof Object); iterCount += 1; } } let promise = fn().next(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem symbol_copy_case : accepts symbol_copy false false = true := by kernel_rfl
theorem symbol_copy_jobs : clock symbol_copy false false = some [2,5,6] := by kernel_rfl
theorem symbol_copy_reply : resultAfter symbol_copy false false = some "done" := by kernel_rfl

private def setter := "let got = false; let assigned; let src = { get x() { got = true; }, set x(v) { assigned = v; } }; let iterCount = 0; async function fn() { for await ([src.x] of [[4]]) { assert.sameValue(got,false); assert.sameValue(assigned,4); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem setter_case : accepts setter true false = true := by kernel_rfl
theorem setter_jobs : clock setter true false = some [2,2,5,6] := by kernel_rfl
theorem setter_reply : resultAfter setter true false = some "unit" := by kernel_rfl
theorem setter_after_got : globalAfter setter true false "got" = some (.flag false) := by kernel_rfl
theorem setter_after_assigned : globalAfter setter true false "assigned" = some (.num 4) := by kernel_rfl

private def getter_copy := "let count = 0; let x; let iterCount = 0; async function fn() { for await ({...x} of [{get v() { count++; return 2; }}]) { assert.sameValue(count,1); verifyProperty(x,\"v\",{ enumerable:true, writable:true, configurable:true, value:2 }); assert.sameValue(x.v,undefined); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem getter_copy_case : accepts getter_copy false true = true := by kernel_rfl
theorem getter_copy_jobs : clock getter_copy false true = some [2,2,2,5,6] := by kernel_rfl
theorem getter_copy_reply : resultAfter getter_copy false true = some "unit" := by kernel_rfl
theorem getter_copy_after_count : globalAfter getter_copy false true "count" = some (.num 1) := by kernel_rfl

private def key_order := "let z; let iterCount = 0; async function fn() { for await ({...z} of [{b:2,a:1}]) { let keys = Object.getOwnPropertyNames(z); assert.sameValue(keys.length,2); assert.sameValue(keys[0],'b'); assert.sameValue(keys[1],'a'); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem key_order_case : accepts key_order true false = true := by kernel_rfl
theorem key_order_jobs : clock key_order true false = some [2,2,2,5,6] := by kernel_rfl
theorem key_order_reply : resultAfter key_order true false = some "unit" := by kernel_rfl

private def close_receiver := "let x; let thisValue; let args; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; return {done:false}; }, return(){ returnCount += 1; thisValue = this; args = arguments; return {}; } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([x] of [iterable]) { assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(thisValue,iterator); assert(!!args); assert.sameValue(args.length,0); iterCount += 1; } } let promise = fn().next(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);"

theorem close_receiver_case : accepts close_receiver true false = true := by kernel_rfl
theorem close_receiver_jobs : clock close_receiver true false = some [2,2,2,2,2,5,6] := by kernel_rfl
theorem close_receiver_reply : resultAfter close_receiver true false = some "done" := by kernel_rfl
theorem close_receiver_after_nextCount : globalAfter close_receiver true false "nextCount" = some (.num 1) := by kernel_rfl
theorem close_receiver_after_returnCount : globalAfter close_receiver true false "returnCount" = some (.num 1) := by kernel_rfl

private def exhausted := "let x; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; return {done:true}; }, return(){ returnCount += 1; return null; } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([x] of [iterable]) { assert.sameValue(nextCount,1); assert.sameValue(returnCount,0); iterCount += 1; } } let promise = fn().next(); promise.then(() => { assert.sameValue(iterCount,1); }).then($DONE,$DONE);"

theorem exhausted_case : accepts exhausted false false = true := by kernel_rfl
theorem exhausted_jobs : clock exhausted false false = some [2,2,5,6] := by kernel_rfl
theorem exhausted_reply : resultAfter exhausted false false = some "done" := by kernel_rfl
theorem exhausted_after_nextCount : globalAfter exhausted false false "nextCount" = some (.num 1) := by kernel_rfl
theorem exhausted_after_returnCount : globalAfter exhausted false false "returnCount" = some (.num 0) := by kernel_rfl

private def step_throws := "let x; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; throw new Test262Error(); }, return(){ returnCount += 1; return null; } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([x] of [iterable]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(nextCount,1); assert.sameValue(returnCount,0); }).then($DONE,$DONE);"

theorem step_throws_case : accepts step_throws true false = true := by kernel_rfl
theorem step_throws_jobs : clock step_throws true false = some [4,4,5] := by kernel_rfl
theorem step_throws_reply : resultAfter step_throws true false = some "Test262Error" := by kernel_rfl
theorem step_throws_after_nextCount : globalAfter step_throws true false "nextCount" = some (.num 1) := by kernel_rfl
theorem step_throws_after_returnCount : globalAfter step_throws true false "returnCount" = some (.num 0) := by kernel_rfl

private def bad_close := "let x; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; return {done:false}; }, return(){ returnCount += 1; return null; } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([x] of [iterable]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

theorem bad_close_case : accepts bad_close true false = true := by kernel_rfl
theorem bad_close_jobs : clock bad_close true false = some [4,4,4,4,5] := by kernel_rfl
theorem bad_close_reply : resultAfter bad_close true false = some "TypeError" := by kernel_rfl
theorem bad_close_after_nextCount : globalAfter bad_close true false "nextCount" = some (.num 1) := by kernel_rfl
theorem bad_close_after_returnCount : globalAfter bad_close true false "returnCount" = some (.num 1) := by kernel_rfl

private def throw_precedes_close := "const c = 3; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; return {done:false}; }, return(){ returnCount += 1; throw new Test262Error(); } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([c] of [iterable]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(c,3); assert.sameValue(iterCount,0); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

theorem throw_precedes_close_case : accepts throw_precedes_close true false = true := by kernel_rfl
theorem throw_precedes_close_jobs : clock throw_precedes_close true false = some [4,4,4,4,4,5] := by kernel_rfl
theorem throw_precedes_close_reply : resultAfter throw_precedes_close true false = some "TypeError" := by kernel_rfl
theorem throw_precedes_close_after_nextCount : globalAfter throw_precedes_close true false "nextCount" = some (.num 1) := by kernel_rfl
theorem throw_precedes_close_after_returnCount : globalAfter throw_precedes_close true false "returnCount" = some (.num 1) := by kernel_rfl
theorem throw_precedes_close_after_c : globalAfter throw_precedes_close true false "c" = some (.num 3) := by kernel_rfl

private def throw_precedes_invalid := "const c = 3; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; return {done:false}; }, return(){ returnCount += 1; return null; } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([c] of [iterable]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(c,3); assert.sameValue(iterCount,0); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

theorem throw_precedes_invalid_case : accepts throw_precedes_invalid true false = true := by kernel_rfl
theorem throw_precedes_invalid_jobs : clock throw_precedes_invalid true false = some [4,4,4,4,4,5] := by kernel_rfl
theorem throw_precedes_invalid_reply : resultAfter throw_precedes_invalid true false = some "TypeError" := by kernel_rfl
theorem throw_precedes_invalid_after_nextCount : globalAfter throw_precedes_invalid true false "nextCount" = some (.num 1) := by kernel_rfl
theorem throw_precedes_invalid_after_returnCount : globalAfter throw_precedes_invalid true false "returnCount" = some (.num 1) := by kernel_rfl
theorem throw_precedes_invalid_after_c : globalAfter throw_precedes_invalid true false "c" = some (.num 3) := by kernel_rfl

theorem refuse_async_break : accepts "let x = 1; let iterCount = 0; async\nfunction fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_arrow_break : accepts "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(()\n=> { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_two_items : accepts "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7],[8]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_then_getter : accepts "let x = 1; let iterCount = 0; async function fn() { for await ({a:x} of [{get then(){ throw new Test262Error(); },a:7}]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_declared_binding : accepts "let x = 1; let iterCount = 0; async function fn() { for await (const [x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_helper_rebound : accepts "let assert; let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_callee_rebound : accepts "let fn; let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_holder_rebound : accepts "let promise; let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_duplicate_let : accepts "let x; let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_late_name : accepts "let z = x; let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_await_target : accepts "let await = 1; let iterCount = 0; async function fn() { for await ([await] of [[7]]) { assert.sameValue(await,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(await,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_lexical_keys : accepts "let keys; let z; let iterCount = 0; async function fn() { for await ({...z} of [{b:2,a:1}]) { let keys = Object.getOwnPropertyNames(z); assert.sameValue(keys.length,2); assert.sameValue(keys[0],'b'); assert.sameValue(keys[1],'a'); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_hoisted_var : accepts "let z; let iterCount = 0; async function fn() { for await ({...z} of [{b:2,a:1}]) { var keys = Object.getOwnPropertyNames(z); assert.sameValue(keys.length,2); assert.sameValue(keys[0],'b'); assert.sameValue(keys[1],'a'); iterCount += 1; } } let promise = fn(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_double_done : accepts "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE); $DONE();" false false = false := by kernel_rfl
theorem refuse_missing_done : accepts "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE);" false false = false := by kernel_rfl
theorem refuse_post_observation : accepts "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,1); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_wrong_class : accepts "let x = 0; const c = 3; let iterCount = 0; async function* fn() { for await ([x,c] of [[5,6]]) { iterCount += 1; } } let promise = fn().next(); promise.then(() => $DONE('unexpected success'),({constructor}) => { assert.sameValue(x,5); assert.sameValue(c,3); assert.sameValue(iterCount,0); assert.sameValue(constructor,Test262Error); }).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_prototype_then : accepts "Array.prototype.then = function() {}; let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_name_in_body : accepts "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); let x; iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,1); },$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl
theorem refuse_invalid_return : accepts "let x; let thisValue; let args; let nextCount = 0; let returnCount = 0; let iterator = { next(){ nextCount += 1; return {done:false}; }, return(){ returnCount += 1; thisValue = this; args = arguments; return\n{}; } }; let iterable = { [Symbol.iterator](){ return iterator; } }; let iterCount = 0; async function* fn() { for await ([x] of [iterable]) { assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(thisValue,iterator); assert(!!args); assert.sameValue(args.length,0); iterCount += 1; } } let promise = fn().next(); promise.then(() => assert.sameValue(iterCount,1),$DONE).then($DONE,$DONE);" false false = false := by kernel_rfl

theorem refuse_wrong_mode : accepts sloppy_free true false = false := by kernel_rfl
theorem refuse_wrong_mode_reverse : accepts strict_free false false = false := by kernel_rfl
theorem refuse_strict_arguments : accepts slot true false = false := by kernel_rfl
theorem refuse_missing_helper : accepts getter_copy false false = false := by kernel_rfl

private def incorrect := "let x = 1; let iterCount = 0; async function fn() { for await ([x] of [[7]]) { assert.sameValue(x,7); iterCount += 1; } } let promise = fn(); promise.then(() => { assert.sameValue(x,7); assert.sameValue(iterCount,2); },$DONE).then($DONE,$DONE);"

theorem failed_counter :
    (do let p ← read incorrect
        let t ← p.run true false 6
        return t.valid p) = some false := by kernel_rfl

-- The refutation is independent of the evaluator budget.
theorem refuted {p : Program} (parsed : read incorrect = some p) :
    ¬ p.Passes true false := by
  have actual := failed_counter
  rw [parsed] at actual
  change (do let t ← p.run true false 6; return t.valid p) = some false at actual
  obtain ⟨t,run,bad⟩ := Async.bind_some actual
  have failed : t.valid p = false := Option.some.inj bad
  exact Program.refute run (fun ok => Bool.noConfusion (ok.1.symm.trans failed))

end JsProof.Test262.AsyncForWrite.Tests

#print axioms JsProof.Test262.AsyncForWrite.Tokens
#print axioms JsProof.Test262.AsyncForWrite.lexAll
#print axioms JsProof.Test262.AsyncForWrite.Listener
#print axioms JsProof.Test262.AsyncForWrite.Observer
#print axioms JsProof.Test262.AsyncForWrite.Names
#print axioms JsProof.Test262.AsyncForWrite.Program
#print axioms JsProof.Test262.AsyncForWrite.asLet
#print axioms JsProof.Test262.AsyncForWrite.declarations
#print axioms JsProof.Test262.AsyncForWrite.iterable
#print axioms JsProof.Test262.AsyncForWrite.prepare
#print axioms JsProof.Test262.AsyncForWrite.setup
#print axioms JsProof.Test262.AsyncForWrite.consumer
#print axioms JsProof.Test262.AsyncForWrite.keyChecks
#print axioms JsProof.Test262.AsyncForWrite.objectNames
#print axioms JsProof.Test262.AsyncForWrite.body
#print axioms JsProof.Test262.AsyncForWrite.start
#print axioms JsProof.Test262.AsyncForWrite.extra
#print axioms JsProof.Test262.AsyncForWrite.count
#print axioms JsProof.Test262.AsyncForWrite.observer
#print axioms JsProof.Test262.AsyncForWrite.occurrences
#print axioms JsProof.Test262.AsyncForWrite.lexical
#print axioms JsProof.Test262.AsyncForWrite.argumentRead
#print axioms JsProof.Test262.AsyncForWrite.simpleSlot
#print axioms JsProof.Test262.AsyncForWrite.single
#print axioms JsProof.Test262.AsyncForWrite.core
#print axioms JsProof.Test262.AsyncForWrite.parse
#print axioms JsProof.Test262.AsyncForWrite.Exit
#print axioms JsProof.Test262.AsyncForWrite.Job
#print axioms JsProof.Test262.AsyncForWrite.Input
#print axioms JsProof.Test262.AsyncForWrite.safe
#print axioms JsProof.Test262.AsyncForWrite.payload
#print axioms JsProof.Test262.AsyncForWrite.allowed
#print axioms JsProof.Test262.AsyncForWrite.enter
#print axioms JsProof.Test262.AsyncForWrite.clear
#print axioms JsProof.Test262.AsyncForWrite.outside
#print axioms JsProof.Test262.AsyncForWrite.initial
#print axioms JsProof.Test262.AsyncForWrite.transport
#print axioms JsProof.Test262.AsyncForWrite.wire
#print axioms JsProof.Test262.AsyncForWrite.protocol
#print axioms JsProof.Test262.AsyncForWrite.Listener.action
#print axioms JsProof.Test262.AsyncForWrite.Listener.notify
#print axioms JsProof.Test262.AsyncForWrite.Listener.matches
#print axioms JsProof.Test262.AsyncForWrite.observePost
#print axioms JsProof.Test262.AsyncForWrite.Stage
#print axioms JsProof.Test262.AsyncForWrite.World
#print axioms JsProof.Test262.AsyncForWrite.World.checks
#print axioms JsProof.Test262.AsyncForWrite.World.response
#print axioms JsProof.Test262.AsyncForWrite.World.valid
#print axioms JsProof.Test262.AsyncForWrite.launch
#print axioms JsProof.Test262.AsyncForWrite.advance
#print axioms JsProof.Test262.AsyncForWrite.names
#print axioms JsProof.Test262.AsyncForWrite.named
#print axioms JsProof.Test262.AsyncForWrite.countBody
#print axioms JsProof.Test262.AsyncForWrite.iteration
#print axioms JsProof.Test262.AsyncForWrite.resume
#print axioms JsProof.Test262.AsyncForWrite.inspect
#print axioms JsProof.Test262.AsyncForWrite.forward
#print axioms JsProof.Test262.AsyncForWrite.handle
#print axioms JsProof.Test262.AsyncForWrite.pop
#print axioms JsProof.Test262.AsyncForWrite.engine
#print axioms JsProof.Test262.AsyncForWrite.Program.run
#print axioms JsProof.Test262.AsyncForWrite.Program.check
#print axioms JsProof.Test262.AsyncForWrite.Program.all
#print axioms JsProof.Test262.AsyncForWrite.clear_here
#print axioms JsProof.Test262.AsyncForWrite.clear_other
#print axioms JsProof.Test262.AsyncForWrite.arguments_enter
#print axioms JsProof.Test262.AsyncForWrite.arguments_restored
#print axioms JsProof.Test262.AsyncForWrite.outside_other
#print axioms JsProof.Test262.AsyncForWrite.outside_heap
#print axioms JsProof.Test262.AsyncForWrite.payload_origin
#print axioms JsProof.Test262.AsyncForWrite.safe_object
#print axioms JsProof.Test262.AsyncForWrite.transported
#print axioms JsProof.Test262.AsyncForWrite.Supplied
#print axioms JsProof.Test262.AsyncForWrite.supplied
#print axioms JsProof.Test262.AsyncForWrite.checked
#print axioms JsProof.Test262.AsyncForWrite.names_exact
#print axioms JsProof.Test262.AsyncForWrite.Matches
#print axioms JsProof.Test262.AsyncForWrite.named_visible
#print axioms JsProof.Test262.AsyncForWrite.body_end
#print axioms JsProof.Test262.AsyncForWrite.either_step
#print axioms JsProof.Test262.AsyncForWrite.Applied
#print axioms JsProof.Test262.AsyncForWrite.applied_iff
#print axioms JsProof.Test262.AsyncForWrite.Applied.normal
#print axioms JsProof.Test262.AsyncForWrite.Applied.first_error
#print axioms JsProof.Test262.AsyncForWrite.visible
#print axioms JsProof.Test262.AsyncForWrite.witnessed
#print axioms JsProof.Test262.AsyncForWrite.visible_origin
#print axioms JsProof.Test262.AsyncForWrite.recorded
#print axioms JsProof.Test262.AsyncForWrite.Retained
#print axioms JsProof.Test262.AsyncForWrite.retains
#print axioms JsProof.Test262.AsyncForWrite.expected_branch
#print axioms JsProof.Test262.AsyncForWrite.seen_after
#print axioms JsProof.Test262.AsyncForWrite.Mark
#print axioms JsProof.Test262.AsyncForWrite.mark
#print axioms JsProof.Test262.AsyncForWrite.Stage.marks
#print axioms JsProof.Test262.AsyncForWrite.Assigned
#print axioms JsProof.Test262.AsyncForWrite.Inspected
#print axioms JsProof.Test262.AsyncForWrite.Delta
#print axioms JsProof.Test262.AsyncForWrite.guard_true
#print axioms JsProof.Test262.AsyncForWrite.Delta.fromForward
#print axioms JsProof.Test262.AsyncForWrite.Delta.fromWrite
#print axioms JsProof.Test262.AsyncForWrite.Delta.fromInspect
#print axioms JsProof.Test262.AsyncForWrite.handled
#print axioms JsProof.Test262.AsyncForWrite.Delta.order
#print axioms JsProof.Test262.AsyncForWrite.Delta.input
#print axioms JsProof.Test262.AsyncForWrite.Assigned.counted
#print axioms JsProof.Test262.AsyncForWrite.Assigned.rejected
#print axioms JsProof.Test262.AsyncForWrite.Assigned.segment
#print axioms JsProof.Test262.AsyncForWrite.Listener.segment
#print axioms JsProof.Test262.AsyncForWrite.Inspected.segment
#print axioms JsProof.Test262.AsyncForWrite.Delta.segment
#print axioms JsProof.Test262.AsyncForWrite.Proven
#print axioms JsProof.Test262.AsyncForWrite.Delta.progress
#print axioms JsProof.Test262.AsyncForWrite.stages
#print axioms JsProof.Test262.AsyncForWrite.Ordered
#print axioms JsProof.Test262.AsyncForWrite.ordered
#print axioms JsProof.Test262.AsyncForWrite.job_effects
#print axioms JsProof.Test262.AsyncForWrite.job_promises
#print axioms JsProof.Test262.AsyncForWrite.subscribers
#print axioms JsProof.Test262.AsyncForWrite.launch_at
#print axioms JsProof.Test262.AsyncForWrite.all_effects
#print axioms JsProof.Test262.AsyncForWrite.fetched_one
#print axioms JsProof.Test262.AsyncForWrite.host_events
#print axioms JsProof.Test262.AsyncForWrite.Accepted
#print axioms JsProof.Test262.AsyncForWrite.Execution
#print axioms JsProof.Test262.AsyncForWrite.Program.Passes
#print axioms JsProof.Test262.AsyncForWrite.Program.sound
#print axioms JsProof.Test262.AsyncForWrite.Program.checked
#print axioms JsProof.Test262.AsyncForWrite.Execution.deterministic
#print axioms JsProof.Test262.AsyncForWrite.Program.refute
#print axioms JsProof.Test262.AsyncForWrite.Execution.replay
#print axioms JsProof.Test262.AsyncForWrite.World.result
#print axioms JsProof.Test262.AsyncForWrite.Post
#print axioms JsProof.Test262.AsyncForWrite.Execution.effects
#print axioms JsProof.Test262.AsyncForWrite.Program.postcondition
#print axioms JsProof.Test262.AsyncForWrite.Post.writes
#print axioms JsProof.Test262.AsyncForWrite.Post.heap
#print axioms JsProof.Test262.AsyncForWrite.Post.interrupted
#print axioms JsProof.Test262.AsyncForWrite.Post.rejected
#print axioms JsProof.Test262.AsyncForWrite.all_iff
#print axioms JsProof.Test262.AsyncForWrite.Pass
#print axioms JsProof.Test262.AsyncForWrite.pass
#print axioms JsProof.Test262.AsyncForWrite.Pass.effects
#print axioms JsProof.Test262.AsyncForWrite.first_subscriber
#print axioms JsProof.Test262.AsyncForWrite.Post.subscribed
#print axioms JsProof.Test262.AsyncForWrite.Post.fulfilled
#print axioms JsProof.Test262.AsyncForWrite.Tests.written_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.written_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.written_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.written_after_x
#print axioms JsProof.Test262.AsyncForWrite.Tests.sloppy_free_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.sloppy_free_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.sloppy_free_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.sloppy_free_after_unresolvable
#print axioms JsProof.Test262.AsyncForWrite.Tests.strict_free_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.strict_free_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.strict_free_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.earlier_write_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.earlier_write_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.earlier_write_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.earlier_write_after_x
#print axioms JsProof.Test262.AsyncForWrite.Tests.earlier_write_after_c
#print axioms JsProof.Test262.AsyncForWrite.Tests.slot_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.slot_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.slot_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.slot_after_arguments
#print axioms JsProof.Test262.AsyncForWrite.Tests.symbol_copy_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.symbol_copy_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.symbol_copy_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.setter_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.setter_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.setter_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.setter_after_got
#print axioms JsProof.Test262.AsyncForWrite.Tests.setter_after_assigned
#print axioms JsProof.Test262.AsyncForWrite.Tests.getter_copy_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.getter_copy_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.getter_copy_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.getter_copy_after_count
#print axioms JsProof.Test262.AsyncForWrite.Tests.key_order_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.key_order_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.key_order_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.close_receiver_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.close_receiver_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.close_receiver_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.close_receiver_after_nextCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.close_receiver_after_returnCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.exhausted_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.exhausted_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.exhausted_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.exhausted_after_nextCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.exhausted_after_returnCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.step_throws_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.step_throws_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.step_throws_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.step_throws_after_nextCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.step_throws_after_returnCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.bad_close_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.bad_close_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.bad_close_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.bad_close_after_nextCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.bad_close_after_returnCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_close_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_close_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_close_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_close_after_nextCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_close_after_returnCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_close_after_c
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_invalid_case
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_invalid_jobs
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_invalid_reply
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_invalid_after_nextCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_invalid_after_returnCount
#print axioms JsProof.Test262.AsyncForWrite.Tests.throw_precedes_invalid_after_c
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_async_break
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_arrow_break
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_two_items
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_then_getter
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_declared_binding
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_helper_rebound
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_callee_rebound
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_holder_rebound
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_duplicate_let
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_late_name
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_await_target
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_lexical_keys
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_hoisted_var
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_double_done
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_missing_done
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_post_observation
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_wrong_class
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_prototype_then
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_name_in_body
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_invalid_return
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_wrong_mode
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_wrong_mode_reverse
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_strict_arguments
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuse_missing_helper
#print axioms JsProof.Test262.AsyncForWrite.Tests.failed_counter
#print axioms JsProof.Test262.AsyncForWrite.Tests.refuted
