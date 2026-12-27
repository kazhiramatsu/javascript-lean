import Test262AsyncReentry
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncReentry.Tests


private def num (n : Nat) := Values.Datum.number (.ofNat n)
private def initially : Fields := ⟨1,.datum (num 4),false⟩
private def closed : Fields := ⟨3,.datum .undef,true⟩
private def ret : Program :=
  .nested (num 4) (.returning (num 9) ⟨2,.datum (num 9),true⟩) (.trap []) initially closed
private def fail : Program :=
  .nested (num 4) (.throwing [65]) (.another (num 7)) initially ⟨3,.caught,true⟩

theorem reentrant_return : checked ret = true := by kernel_rfl
theorem reentrant_throw : checked fail = true := by kernel_rfl
theorem empty_throws : checked (.message []) = false := by kernel_rfl
theorem assignment_succeeds : checked (.message [65]) = true := by kernel_rfl
theorem synced : checked (.one .ret false) = true := by kernel_rfl
theorem fulfilled_next : checked (.one .next true) = true := by kernel_rfl

private def read (s : String) : Option Program := do
  let .ok tokens := lexAll s | none
  parse tokens

private def accepts (mode : Bool) (s : String) := (read s).any (checkFor mode)

private def producer (stop : String) :=
  "var iter;var executionorder=0;var valueisset=false;async function*g(){iter.return(9).then("
  ++ "function(result){assert(valueisset);assert.sameValue(++executionorder,2);"
  ++ "assert.sameValue(result.value,9);assert.sameValue(result.done,true)}).catch($DONE);"
  ++ "valueisset=true;" ++ stop ++ ";throw new Test262Error('unreachable')}iter=g();"

private def begin := "iter.next().then(function(result){"
private def reportBoth := ".then($DONE,$DONE)"
private def retScript (stop a : String) :=
  producer stop ++ begin ++ "assert.sameValue(++executionorder," ++ a ++ ");"
  ++ "assert.sameValue(result.value,4);assert.sameValue(result.done,false);" ++ begin
  ++ "assert.sameValue(++executionorder,3);assert.sameValue(result.value,undefined);"
  ++ "assert.sameValue(result.done,true)})" ++ reportBoth ++ "}).catch($DONE)"

private def throwScript (bump : String) :=
  "var iter,result;var thrownErr=new Error('reason');var caughtErr;var order=0;var promises=[]\n"
  ++ "async function*g(){iter.throw(thrownErr).then(function(){$DONE(new Test262Error('bad'))},"
  ++ "function(e){caughtErr=e;order" ++ bump ++ "});yield 4;yield 8}iter=g();"
  ++ begin ++ "assert.sameValue(++order,1);assert.sameValue(result.value,4);"
  ++ "assert.sameValue(result.done,false);" ++ begin ++ "assert.sameValue(++order,3);"
  ++ "assert.sameValue(caughtErr,thrownErr);assert.sameValue(result.done,true)})"
  ++ reportBoth ++ "}).catch($DONE)"

theorem active : accepts true (retScript "yield 4" "1") = true := by kernel_rfl
theorem rejected : accepts true (throwScript "++") = true := by kernel_rfl

private def simple (method : String) := "async function* g(){}var result=g()."
  ++ method ++ "()\nassert(result instanceof Promise)"
private def shape (m : String) := "async function* g(){}g()." ++ m ++ "().then(function(result){"
  ++ "assert(Object.prototype.hasOwnProperty.call(result,'value'));"
  ++ "assert(Object.prototype.hasOwnProperty.call(result,'done'));"
  ++ "assert.sameValue(Object.getPrototypeOf(result),Object.prototype)})" ++ reportBoth
private def branch (msg op : String) := "async function*g(){}var errormessage='" ++ msg
  ++ "'\nvar result=g().throw(new Test262Error(errormessage))\nassert(result instanceof Promise)\n"
  ++ "result.then(function(){throw new Test262Error('unexpected')},function(e){if(!(e.message"
  ++ op ++ "errormessage)){throw new Test262Error('bad'+e)}})" ++ reportBoth

theorem sync : accepts false (simple "next") = true := by kernel_rfl
theorem sync_return : accepts false (simple "return") = true := by kernel_rfl
theorem prototype : accepts true (shape "next") = true := by kernel_rfl
theorem prototype_return : accepts true (shape "return") = true := by kernel_rfl
theorem rejection : accepts true (branch "assigned" "=") = true := by kernel_rfl
theorem no_empty : accepts true (branch "" "=") = false := by kernel_rfl
theorem no_compare : (read (branch "assigned" "===")).isNone = true := by kernel_rfl
theorem no_wrong_mode : accepts true (simple "return") = false := by kernel_rfl
theorem no_wrong_sync : accepts false (shape "next") = false := by kernel_rfl
theorem no_trailing : (read (simple "next" ++ ";g()")).isNone = true := by kernel_rfl
theorem no_other_order : accepts true (retScript "yield 4" "2") = false := by kernel_rfl
theorem no_wrong_value : accepts true (retScript "yield 8" "1") = false := by kernel_rfl
theorem no_broken_line : (read (retScript "yield/*\n*/4" "1")).isNone = true := by kernel_rfl
theorem no_postfix_break : (read (throwScript "/*\n*/++")).isNone = true := by kernel_rfl
theorem underbudget : (driver ret).check 7 = false := by kernel_rfl
theorem independent_message :
    write (errorHeap [65]) [66] = some (false,errorHeap [66]) := by kernel_rfl


end JsProof.Test262.AsyncReentry.Tests

#print axioms JsProof.Test262.AsyncReentry.shape
#print axioms JsProof.Test262.AsyncReentry.result_shape
#print axioms JsProof.Test262.AsyncReentry.errorHeap
#print axioms JsProof.Test262.AsyncReentry.write
#print axioms JsProof.Test262.AsyncReentry.assignment
#print axioms JsProof.Test262.AsyncReentry.branch
#print axioms JsProof.Test262.AsyncReentry.empty_raises
#print axioms JsProof.Test262.AsyncReentry.Expected
#print axioms JsProof.Test262.AsyncReentry.Fields
#print axioms JsProof.Test262.AsyncReentry.Tail
#print axioms JsProof.Test262.AsyncReentry.Interrupt
#print axioms JsProof.Test262.AsyncReentry.Interrupt.request
#print axioms JsProof.Test262.AsyncReentry.Interrupt.reply
#print axioms JsProof.Test262.AsyncReentry.Simple
#print axioms JsProof.Test262.AsyncReentry.Simple.request
#print axioms JsProof.Test262.AsyncReentry.Program
#print axioms JsProof.Test262.AsyncReentry.Program.asyncFlag
#print axioms JsProof.Test262.AsyncReentry.Phase
#print axioms JsProof.Test262.AsyncReentry.Stamp
#print axioms JsProof.Test262.AsyncReentry.Task
#print axioms JsProof.Test262.AsyncReentry.Task.stamp
#print axioms JsProof.Test262.AsyncReentry.Actor
#print axioms JsProof.Test262.AsyncReentry.Op
#print axioms JsProof.Test262.AsyncReentry.Transition
#print axioms JsProof.Test262.AsyncReentry.World
#print axioms JsProof.Test262.AsyncReentry.resultFields
#print axioms JsProof.Test262.AsyncReentry.increments
#print axioms JsProof.Test262.AsyncReentry.afterYield
#print axioms JsProof.Test262.AsyncReentry.tail_skipped
#print axioms JsProof.Test262.AsyncReentry.throw_now
#print axioms JsProof.Test262.AsyncReentry.return_awaits
#print axioms JsProof.Test262.AsyncReentry.waitOps
#print axioms JsProof.Test262.AsyncReentry.drain
#print axioms JsProof.Test262.AsyncReentry.finish
#print axioms JsProof.Test262.AsyncReentry.finish_reply
#print axioms JsProof.Test262.AsyncReentry.ordered_close
#print axioms JsProof.Test262.AsyncReentry.yielded
#print axioms JsProof.Test262.AsyncReentry.continueAt
#print axioms JsProof.Test262.AsyncReentry.submitLast
#print axioms JsProof.Test262.AsyncReentry.queue_while_executing
#print axioms JsProof.Test262.AsyncReentry.immediate_when_completed
#print axioms JsProof.Test262.AsyncReentry.instanceOfPromise
#print axioms JsProof.Test262.AsyncReentry.watch
#print axioms JsProof.Test262.AsyncReentry.protect
#print axioms JsProof.Test262.AsyncReentry.firstRequest
#print axioms JsProof.Test262.AsyncReentry.initialInstance
#print axioms JsProof.Test262.AsyncReentry.onEmpty
#print axioms JsProof.Test262.AsyncReentry.onThrow
#print axioms JsProof.Test262.AsyncReentry.enters
#print axioms JsProof.Test262.AsyncReentry.nested
#print axioms JsProof.Test262.AsyncReentry.start
#print axioms JsProof.Test262.AsyncReentry.starts_empty
#print axioms JsProof.Test262.AsyncReentry.queued_before_yield
#print axioms JsProof.Test262.AsyncReentry.empty_next
#print axioms JsProof.Test262.AsyncReentry.empty_return
#print axioms JsProof.Test262.AsyncReentry.delivered
#print axioms JsProof.Test262.AsyncReentry.success
#print axioms JsProof.Test262.AsyncReentry.failure
#print axioms JsProof.Test262.AsyncReentry.inspectResult
#print axioms JsProof.Test262.AsyncReentry.first
#print axioms JsProof.Test262.AsyncReentry.middle
#print axioms JsProof.Test262.AsyncReentry.last
#print axioms JsProof.Test262.AsyncReentry.report
#print axioms JsProof.Test262.AsyncReentry.dispatch
#print axioms JsProof.Test262.AsyncReentry.mark
#print axioms JsProof.Test262.AsyncReentry.next
#print axioms JsProof.Test262.AsyncReentry.recorded
#print axioms JsProof.Test262.AsyncReentry.reason_saved
#print axioms JsProof.Test262.AsyncReentry.rejection_handler
#print axioms JsProof.Test262.AsyncReentry.finalMessage
#print axioms JsProof.Test262.AsyncReentry.View
#print axioms JsProof.Test262.AsyncReentry.view
#print axioms JsProof.Test262.AsyncReentry.expected
#print axioms JsProof.Test262.AsyncReentry.driver
#print axioms JsProof.Test262.AsyncReentry.checked
#print axioms JsProof.Test262.AsyncReentry.Execution
#print axioms JsProof.Test262.AsyncReentry.observed
#print axioms JsProof.Test262.AsyncReentry.native_promise
#print axioms JsProof.Test262.AsyncReentry.ordered
#print axioms JsProof.Test262.AsyncReentry.schedule
#print axioms JsProof.Test262.AsyncReentry.exact_budget
#print axioms JsProof.Test262.AsyncReentry.check_iff
#print axioms JsProof.Test262.AsyncReentry.done_once
#print axioms JsProof.Test262.AsyncReentry.Tokens
#print axioms JsProof.Test262.AsyncReentry.lexAll
#print axioms JsProof.Test262.AsyncReentry.generator
#print axioms JsProof.Test262.AsyncReentry.invoke
#print axioms JsProof.Test262.AsyncReentry.simpleRequest
#print axioms JsProof.Test262.AsyncReentry.assertedInstance
#print axioms JsProof.Test262.AsyncReentry.thrown
#print axioms JsProof.Test262.AsyncReentry.rejection
#print axioms JsProof.Test262.AsyncReentry.empty
#print axioms JsProof.Test262.AsyncReentry.expectedDatum
#print axioms JsProof.Test262.AsyncReentry.fields
#print axioms JsProof.Test262.AsyncReentry.yielding
#print axioms JsProof.Test262.AsyncReentry.observe
#print axioms JsProof.Test262.AsyncReentry.interruptReturn
#print axioms JsProof.Test262.AsyncReentry.interruptThrow
#print axioms JsProof.Test262.AsyncReentry.parse
#print axioms JsProof.Test262.AsyncReentry.checkFor
#print axioms JsProof.Test262.AsyncReentry.mode
#print axioms JsProof.Test262.AsyncReentry.Pass
#print axioms JsProof.Test262.AsyncReentry.pass
#print axioms JsProof.Test262.AsyncReentry.checks_true
#print axioms JsProof.Test262.AsyncReentry.message_written
#print axioms JsProof.Test262.AsyncReentry.Pass.observed
#print axioms JsProof.Test262.AsyncReentry.Pass.replay
#print axioms JsProof.Test262.AsyncReentry.Tests.reentrant_return
#print axioms JsProof.Test262.AsyncReentry.Tests.reentrant_throw
#print axioms JsProof.Test262.AsyncReentry.Tests.empty_throws
#print axioms JsProof.Test262.AsyncReentry.Tests.assignment_succeeds
#print axioms JsProof.Test262.AsyncReentry.Tests.synced
#print axioms JsProof.Test262.AsyncReentry.Tests.fulfilled_next
#print axioms JsProof.Test262.AsyncReentry.Tests.active
#print axioms JsProof.Test262.AsyncReentry.Tests.rejected
#print axioms JsProof.Test262.AsyncReentry.Tests.sync
#print axioms JsProof.Test262.AsyncReentry.Tests.sync_return
#print axioms JsProof.Test262.AsyncReentry.Tests.prototype
#print axioms JsProof.Test262.AsyncReentry.Tests.prototype_return
#print axioms JsProof.Test262.AsyncReentry.Tests.rejection
#print axioms JsProof.Test262.AsyncReentry.Tests.no_empty
#print axioms JsProof.Test262.AsyncReentry.Tests.no_compare
#print axioms JsProof.Test262.AsyncReentry.Tests.no_wrong_mode
#print axioms JsProof.Test262.AsyncReentry.Tests.no_wrong_sync
#print axioms JsProof.Test262.AsyncReentry.Tests.no_trailing
#print axioms JsProof.Test262.AsyncReentry.Tests.no_other_order
#print axioms JsProof.Test262.AsyncReentry.Tests.no_wrong_value
#print axioms JsProof.Test262.AsyncReentry.Tests.no_broken_line
#print axioms JsProof.Test262.AsyncReentry.Tests.no_postfix_break
#print axioms JsProof.Test262.AsyncReentry.Tests.underbudget
#print axioms JsProof.Test262.AsyncReentry.Tests.independent_message
