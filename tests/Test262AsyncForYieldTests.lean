import Test262Reflexivity
import Test262AsyncForYield
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForYield.Tests


private def read (text : String) : Option Program := do
  let .ok tokens := lexAll text | none
  parse tokens

private def accepts (text : String) : Bool := (read text).any Program.all

private def ran (text : String) (budget : Nat) : Bool :=
  (read text).any (fun p => (p.run true budget).isSome)

private def effects (text : String) :
    Option (Bool × Route × Option AsyncGen.Fault × Nat × Nat) := do
  let p ← read text
  let s ← p.run true 9
  let .reported obs := s.phase | none
  let error := match obs.last.result with
    | .ok () => none
    | .error e => AsyncForBinding.fault e
  return (obs.last.call.first.done,obs.last.route,error,obs.last.call.before.checks,obs.final.checks)

private def bare := "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });"

theorem bare_case : accepts bare = true := by kernel_rfl
theorem bare_effects : effects bare = some (false,.exhausted,none,3,7) := by kernel_rfl
theorem bare_runs : ran bare 8 = true := by kernel_rfl
theorem bare_short : ran bare 7 = false := by kernel_rfl

private def key_before_step := "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.next('prop').then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x.prop,1); assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,1); }).then($DONE,$DONE); },$DONE).catch($DONE);"

theorem key_before_step_case : accepts key_before_step = true := by kernel_rfl
theorem key_before_step_effects : effects key_before_step = some (false,.exhausted,none,5,11) := by kernel_rfl
theorem key_before_step_runs : ran key_before_step 9 = true := by kernel_rfl
theorem key_before_step_short : ran key_before_step 8 = false := by kernel_rfl

private def return_before_step := "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.return().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x.prop,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE); },$DONE).catch($DONE);"

theorem return_before_step_case : accepts return_before_step = true := by kernel_rfl
theorem return_before_step_effects : effects return_before_step = some (false,.closing,none,5,11) := by kernel_rfl
theorem return_before_step_runs : ran return_before_step 9 = true := by kernel_rfl
theorem return_before_step_short : ran return_before_step 8 = false := by kernel_rfl

private def default_after_step := "let x=3; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {done:false,value:undefined}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x=yield] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,3); assert.sameValue(nextCount,1); assert.sameValue(returnCount,0); iter.return().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,3); assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE); },$DONE).catch($DONE);"

theorem default_after_step_case : accepts default_after_step = true := by kernel_rfl
theorem default_after_step_effects : effects default_after_step = some (false,.closing,none,5,11) := by kernel_rfl
theorem default_after_step_runs : ran default_after_step 9 = true := by kernel_rfl
theorem default_after_step_short : ran default_after_step 8 = false := by kernel_rfl

private def write_before_key := "let a=0; let x={}; let iterCount = 0; async function* fn() { for await ([a,x[yield]] of [[7,8]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(a,7); assert.sameValue(x.prop,undefined); iter.next('prop').then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(a,7); assert.sameValue(x.prop,8); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });"

theorem write_before_key_case : accepts write_before_key = true := by kernel_rfl
theorem write_before_key_effects : effects write_before_key = some (false,.exhausted,none,4,9) := by kernel_rfl
theorem write_before_key_runs : ran write_before_key 8 = true := by kernel_rfl
theorem write_before_key_short : ran write_before_key 7 = false := by kernel_rfl

private def throw_beats_return := "const x=1; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {done:false,value:undefined}; },return(){ returnCount += 1; throw new Test262Error(); } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x=yield] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); assert.sameValue(nextCount,1); assert.sameValue(returnCount,0); iter.next(4).then(() => $DONE('wrong fulfillment'),({constructor}) => { assert.sameValue(x,1); assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE); },$DONE).catch($DONE);"

theorem throw_beats_return_case : accepts throw_beats_return = true := by kernel_rfl
theorem throw_beats_return_effects : effects throw_beats_return = some (false,.closing,some .typeError,5,10) := by kernel_rfl
theorem throw_beats_return_runs : ran throw_beats_return 8 = true := by kernel_rfl
theorem throw_beats_return_short : ran throw_beats_return 7 = false := by kernel_rfl

private def completed_once := "let x; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,1); assert.sameValue(iterCount,1); assert.sameValue(returnCount,1); iter.return().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,1); }).then($DONE,$DONE); },$DONE).catch($DONE);"

theorem completed_once_case : accepts completed_once = true := by kernel_rfl
theorem completed_once_effects : effects completed_once = some (true,.completed,none,5,10) := by kernel_rfl
theorem completed_once_runs : ran completed_once 9 = true := by kernel_rfl
theorem completed_once_short : ran completed_once 8 = false := by kernel_rfl

private def close_error := "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; throw new Test262Error(); } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.return().then(() => $DONE('wrong fulfillment'),({constructor}) => { assert.sameValue(nextCount,0); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); assert.sameValue(constructor,Test262Error); }).then($DONE,$DONE); },$DONE).catch($DONE);"

theorem close_error_case : accepts close_error = true := by kernel_rfl
theorem close_error_effects : effects close_error = some (false,.closing,some .testError,5,9) := by kernel_rfl
theorem close_error_runs : ran close_error 9 = true := by kernel_rfl
theorem close_error_short : ran close_error 8 = false := by kernel_rfl

theorem refuse_async_line : accepts "let x=1; let iterCount = 0; async\nfunction* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_arrow_line : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result\n=> { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_second_missing : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_second_extra : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5,6).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_argument_mismatch : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(6).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_early_write : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,5); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_premature_finish : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_no_pause : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[7]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_two_yields : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield,x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_return_argument : accepts "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.return(1).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x.prop,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE); },$DONE).catch($DONE);" = false := by kernel_rfl
theorem refuse_return_runs_body : accepts "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.return().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x.prop,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,1); assert.sameValue(iterCount,1); }).then($DONE,$DONE); },$DONE).catch($DONE);" = false := by kernel_rfl
theorem refuse_wrong_cause : accepts "const x=1; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {done:false,value:undefined}; },return(){ returnCount += 1; throw new Test262Error(); } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x=yield] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); assert.sameValue(nextCount,1); assert.sameValue(returnCount,0); iter.next(4).then(() => $DONE('wrong fulfillment'),({constructor}) => { assert.sameValue(x,1); assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); assert.sameValue(constructor,Test262Error); }).then($DONE,$DONE); },$DONE).catch($DONE);" = false := by kernel_rfl
theorem refuse_step_before_key : accepts "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,1); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.next('prop').then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x.prop,1); assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,1); }).then($DONE,$DONE); },$DONE).catch($DONE);" = false := by kernel_rfl
theorem refuse_default_before_step : accepts "let x=3; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {done:false,value:undefined}; },return(){ returnCount += 1; return {}; } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x=yield] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,3); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); iter.return().then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,3); assert.sameValue(nextCount,1); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); }).then($DONE,$DONE); },$DONE).catch($DONE);" = false := by kernel_rfl
theorem refuse_throwing_close : accepts "let x={}; let nextCount=0; let returnCount=0; let iterator={ next(){ nextCount += 1; return {value:nextCount,done:nextCount>5}; },return(){ returnCount += 1; throw new Test262Error(); } }; let iterable={ [Symbol.iterator]() { return iterator; } }; let iterCount = 0; async function* fn() { for await ([x[yield]] of [iterable]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(nextCount,0); assert.sameValue(returnCount,0); assert.sameValue(x.prop,undefined); iter.return().then(() => $DONE('wrong fulfillment'),({constructor}) => { assert.sameValue(nextCount,0); assert.sameValue(returnCount,1); assert.sameValue(iterCount,0); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE); },$DONE).catch($DONE);" = false := by kernel_rfl
theorem refuse_name_capture : accepts "let iter; let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_shadow_check : accepts "let assert; let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_result_alias : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(iterationResult => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_missing_done : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }); });" = false := by kernel_rfl
theorem refuse_duplicate_done : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); $DONE(); });" = false := by kernel_rfl
theorem refuse_caller_changed : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next(12).then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_hidden_then : accepts "Array.prototype.then = function() {}; let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl
theorem refuse_extra_input : accepts "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[],[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,false); assert.sameValue(result.value,undefined); assert.sameValue(x,1); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });" = false := by kernel_rfl

private def incorrect := "let x=1; let iterCount = 0; async function* fn() { for await ([x=yield] of [[]]) { iterCount += 1; } } let iter = fn(); iter.next().then(result => { assert.sameValue(result.done,true); iter.next(5).then(result => { assert.sameValue(result.done,true); assert.sameValue(result.value,undefined); assert.sameValue(x,5); assert.sameValue(iterCount,1); }).then($DONE,$DONE); });"

theorem incorrect_shape :
    (read incorrect).map (fun p => (p.yields,p.first)) =
      some (true,[.done (.flag true)]) := by kernel_rfl

theorem no_budget_works {p : Program} (parsed : read incorrect = some p) (strict : Bool) :
    ¬ p.Passes strict := by
  have evidence := incorrect_shape
  rw [parsed,Option.map_some] at evidence
  have both := Option.some.inj evidence
  exact Program.refute_done (checks := []) (congrArg Prod.fst both) (congrArg Prod.snd both)

end JsProof.Test262.AsyncForYield.Tests

#print axioms JsProof.Test262.AsyncForYield.Tokens
#print axioms JsProof.Test262.AsyncForYield.lexAll
#print axioms JsProof.Test262.AsyncForYield.Check
#print axioms JsProof.Test262.AsyncForYield.Request
#print axioms JsProof.Test262.AsyncForYield.Listener
#print axioms JsProof.Test262.AsyncForYield.Program
#print axioms JsProof.Test262.AsyncForYield.parameter
#print axioms JsProof.Test262.AsyncForYield.classify
#print axioms JsProof.Test262.AsyncForYield.parameters
#print axioms JsProof.Test262.AsyncForYield.success
#print axioms JsProof.Test262.AsyncForYield.second
#print axioms JsProof.Test262.AsyncForYield.request
#print axioms JsProof.Test262.AsyncForYield.increments
#print axioms JsProof.Test262.AsyncForYield.parse
#print axioms JsProof.Test262.AsyncForYield.Program.base
#print axioms JsProof.Test262.AsyncForYield.First
#print axioms JsProof.Test262.AsyncForYield.First.done
#print axioms JsProof.Test262.AsyncForYield.Invocation
#print axioms JsProof.Test262.AsyncForYield.Route
#print axioms JsProof.Test262.AsyncForYield.Last
#print axioms JsProof.Test262.AsyncForYield.Summary
#print axioms JsProof.Test262.AsyncForYield.beginHead
#print axioms JsProof.Test262.AsyncForYield.check
#print axioms JsProof.Test262.AsyncForYield.invoke
#print axioms JsProof.Test262.AsyncForYield.afterNext
#print axioms JsProof.Test262.AsyncForYield.resumeNext
#print axioms JsProof.Test262.AsyncForYield.resumeReturn
#print axioms JsProof.Test262.AsyncForYield.inspect
#print axioms JsProof.Test262.AsyncForYield.Tag
#print axioms JsProof.Test262.AsyncForYield.Job
#print axioms JsProof.Test262.AsyncForYield.Tasks
#print axioms JsProof.Test262.AsyncForYield.Op
#print axioms JsProof.Test262.AsyncForYield.Op.apply
#print axioms JsProof.Test262.AsyncForYield.issue
#print axioms JsProof.Test262.AsyncForYield.applied
#print axioms JsProof.Test262.AsyncForYield.issued
#print axioms JsProof.Test262.AsyncForYield.ready
#print axioms JsProof.Test262.AsyncForYield.reply
#print axioms JsProof.Test262.AsyncForYield.wrapped
#print axioms JsProof.Test262.AsyncForYield.adapter
#print axioms JsProof.Test262.AsyncForYield.awaitValue
#print axioms JsProof.Test262.AsyncForYield.start
#print axioms JsProof.Test262.AsyncForYield.awaitClose
#print axioms JsProof.Test262.AsyncForYield.nested
#print axioms JsProof.Test262.AsyncForYield.secondReply
#print axioms JsProof.Test262.AsyncForYield.launched
#print axioms JsProof.Test262.AsyncForYield.Phase
#print axioms JsProof.Test262.AsyncForYield.Transition
#print axioms JsProof.Test262.AsyncForYield.enter
#print axioms JsProof.Test262.AsyncForYield.next
#print axioms JsProof.Test262.AsyncForYield.leave
#print axioms JsProof.Test262.AsyncForYield.dispatch
#print axioms JsProof.Test262.AsyncForYield.World
#print axioms JsProof.Test262.AsyncForYield.launch
#print axioms JsProof.Test262.AsyncForYield.pop
#print axioms JsProof.Test262.AsyncForYield.notify
#print axioms JsProof.Test262.AsyncForYield.handle
#print axioms JsProof.Test262.AsyncForYield.engine
#print axioms JsProof.Test262.AsyncForYield.Program.run
#print axioms JsProof.Test262.AsyncForYield.stored
#print axioms JsProof.Test262.AsyncForYield.stored_iff
#print axioms JsProof.Test262.AsyncForYield.World.valid
#print axioms JsProof.Test262.AsyncForYield.Program.check
#print axioms JsProof.Test262.AsyncForYield.Program.all
#print axioms JsProof.Test262.AsyncForYield.located
#print axioms JsProof.Test262.AsyncForYield.finished
#print axioms JsProof.Test262.AsyncForYield.invoked
#print axioms JsProof.Test262.AsyncForYield.resumed
#print axioms JsProof.Test262.AsyncForYield.normal_next
#print axioms JsProof.Test262.AsyncForYield.returned
#print axioms JsProof.Test262.AsyncForYield.Observed
#print axioms JsProof.Test262.AsyncForYield.inspected
#print axioms JsProof.Test262.AsyncForYield.Mark
#print axioms JsProof.Test262.AsyncForYield.marks
#print axioms JsProof.Test262.AsyncForYield.First.path
#print axioms JsProof.Test262.AsyncForYield.Invocation.path
#print axioms JsProof.Test262.AsyncForYield.Last.active
#print axioms JsProof.Test262.AsyncForYield.Last.path
#print axioms JsProof.Test262.AsyncForYield.Summary.path
#print axioms JsProof.Test262.AsyncForYield.Phase.path
#print axioms JsProof.Test262.AsyncForYield.Called
#print axioms JsProof.Test262.AsyncForYield.Processed
#print axioms JsProof.Test262.AsyncForYield.Seen
#print axioms JsProof.Test262.AsyncForYield.Enabled
#print axioms JsProof.Test262.AsyncForYield.Progress
#print axioms JsProof.Test262.AsyncForYield.entered
#print axioms JsProof.Test262.AsyncForYield.requested
#print axioms JsProof.Test262.AsyncForYield.left
#print axioms JsProof.Test262.AsyncForYield.advanced
#print axioms JsProof.Test262.AsyncForYield.handled
#print axioms JsProof.Test262.AsyncForYield.followed
#print axioms JsProof.Test262.AsyncForYield.queue
#print axioms JsProof.Test262.AsyncForYield.Execution
#print axioms JsProof.Test262.AsyncForYield.Program.Passes
#print axioms JsProof.Test262.AsyncForYield.Program.sound
#print axioms JsProof.Test262.AsyncForYield.Program.checked
#print axioms JsProof.Test262.AsyncForYield.Execution.deterministic
#print axioms JsProof.Test262.AsyncForYield.Execution.replay
#print axioms JsProof.Test262.AsyncForYield.origin
#print axioms JsProof.Test262.AsyncForYield.World.completed
#print axioms JsProof.Test262.AsyncForYield.Post
#print axioms JsProof.Test262.AsyncForYield.Execution.effects
#print axioms JsProof.Test262.AsyncForYield.Program.postcondition
#print axioms JsProof.Test262.AsyncForYield.Post.subscribed
#print axioms JsProof.Test262.AsyncForYield.Post.suspended
#print axioms JsProof.Test262.AsyncForYield.Post.next
#print axioms JsProof.Test262.AsyncForYield.Post.returning
#print axioms JsProof.Test262.AsyncForYield.Post.completed
#print axioms JsProof.Test262.AsyncForYield.Program.refute_done
#print axioms JsProof.Test262.AsyncForYield.Pass
#print axioms JsProof.Test262.AsyncForYield.pass
#print axioms JsProof.Test262.AsyncForYield.Pass.effects
#print axioms JsProof.Test262.AsyncForYield.Tests.bare_case
#print axioms JsProof.Test262.AsyncForYield.Tests.bare_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.bare_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.bare_short
#print axioms JsProof.Test262.AsyncForYield.Tests.key_before_step_case
#print axioms JsProof.Test262.AsyncForYield.Tests.key_before_step_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.key_before_step_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.key_before_step_short
#print axioms JsProof.Test262.AsyncForYield.Tests.return_before_step_case
#print axioms JsProof.Test262.AsyncForYield.Tests.return_before_step_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.return_before_step_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.return_before_step_short
#print axioms JsProof.Test262.AsyncForYield.Tests.default_after_step_case
#print axioms JsProof.Test262.AsyncForYield.Tests.default_after_step_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.default_after_step_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.default_after_step_short
#print axioms JsProof.Test262.AsyncForYield.Tests.write_before_key_case
#print axioms JsProof.Test262.AsyncForYield.Tests.write_before_key_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.write_before_key_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.write_before_key_short
#print axioms JsProof.Test262.AsyncForYield.Tests.throw_beats_return_case
#print axioms JsProof.Test262.AsyncForYield.Tests.throw_beats_return_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.throw_beats_return_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.throw_beats_return_short
#print axioms JsProof.Test262.AsyncForYield.Tests.completed_once_case
#print axioms JsProof.Test262.AsyncForYield.Tests.completed_once_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.completed_once_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.completed_once_short
#print axioms JsProof.Test262.AsyncForYield.Tests.close_error_case
#print axioms JsProof.Test262.AsyncForYield.Tests.close_error_effects
#print axioms JsProof.Test262.AsyncForYield.Tests.close_error_runs
#print axioms JsProof.Test262.AsyncForYield.Tests.close_error_short
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_async_line
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_arrow_line
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_second_missing
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_second_extra
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_argument_mismatch
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_early_write
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_premature_finish
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_no_pause
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_two_yields
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_return_argument
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_return_runs_body
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_wrong_cause
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_step_before_key
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_default_before_step
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_throwing_close
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_name_capture
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_shadow_check
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_result_alias
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_missing_done
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_duplicate_done
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_caller_changed
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_hidden_then
#print axioms JsProof.Test262.AsyncForYield.Tests.refuse_extra_input
#print axioms JsProof.Test262.AsyncForYield.Tests.incorrect_shape
#print axioms JsProof.Test262.AsyncForYield.Tests.no_budget_works
