import Test262TryFinally
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryFinally.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def fixture (first rescue always assertion : String) (count : String := "1") :=
  "var count={catch:0,finally:0}; var fn=function(){try{" ++ first ++
  ";}catch(e){count.catch+=1;" ++ rescue ++ ";}finally{count.finally+=1;" ++
  always ++ ";}return 'fall';};" ++ assertion ++
  ";assert.sameValue(count.catch," ++ count ++ ",'catch');" ++
  "assert.sameValue(count.finally,1,'cleanup');"

def expected := "assert.sameValue(fn(),'last',fn,'answer')"
def exception := "assert.throws(Test262Error,fn,'answer')"

theorem returnWins : accepted (fixture "throw 'start'" "throw 'second'" "return 'last'" expected) =
    true := by kernel_rfl

theorem throwsString : accepted (fixture "throw 'start'" "return 'outer'" "throw 'last'" exception) =
    false := by kernel_rfl

theorem normalKeeps : accepted (fixture "throw 'init'" "return 'last'" "'ignored'" expected) =
    true := by kernel_rfl

theorem normalThrows : accepted (fixture "throw 'x'" "throw new Test262Error('fault')" "'y'"
    exception) = true := by kernel_rfl

theorem falling : accepted (fixture "'init'" "return 'miss'" "'cleanup'"
    "assert.sameValue(fn(),'fall','answer')" "0") = true := by kernel_rfl

theorem wrongCounter : accepted (fixture "return 'done'" "throw 'miss'" "return 'last'" expected) =
    false := by kernel_rfl

theorem lineAfterThrow : accepted (fixture "throw\n'value'" "'absent'" "return 'last'" expected) =
    false := by kernel_rfl

theorem lineAfterReturn : accepted (fixture "return\n'done'" "'absent'" "return 'last'"
    expected "0") = false := by kernel_rfl

theorem noExtraInvocation : accepted (fixture "throw 'x'" "'ignored'" "return 'last'"
    "assert.sameValue(fn(),'last',fn(),'again')") = false := by kernel_rfl

theorem trailingCode : accepted (fixture "throw 'x'" "'ignored'" "return 'last'"
    expected ++ "fn();") = false := by kernel_rfl

end JsProof.Test262.TryFinally.Tests

#print axioms JsProof.Test262.TryFlow.discharge
#print axioms JsProof.Test262.TryFlow.Discharged
#print axioms JsProof.Test262.TryFlow.discharge_iff
#print axioms JsProof.Test262.TryFlow.call
#print axioms JsProof.Test262.TryFlow.Called
#print axioms JsProof.Test262.TryFlow.call_iff
#print axioms JsProof.Test262.TryFlow.Called.deterministic
#print axioms JsProof.Test262.TryFlow.cleanup_return
#print axioms JsProof.Test262.TryFlow.cleanup_throw
#print axioms JsProof.Test262.TryFlow.cleanup_normal
#print axioms JsProof.Test262.TryFinally.Payload
#print axioms JsProof.Test262.TryFinally.Step
#print axioms JsProof.Test262.TryFinally.Step.done
#print axioms JsProof.Test262.TryFinally.Step.exit
#print axioms JsProof.Test262.TryFinally.Step.discharged
#print axioms JsProof.Test262.TryFinally.Effect
#print axioms JsProof.Test262.TryFinally.Store
#print axioms JsProof.Test262.TryFinally.enter
#print axioms JsProof.Test262.TryFinally.caught
#print axioms JsProof.Test262.TryFinally.clean
#print axioms JsProof.Test262.TryFinally.Body
#print axioms JsProof.Test262.TryFinally.Body.begin
#print axioms JsProof.Test262.TryFinally.Body.handle
#print axioms JsProof.Test262.TryFinally.Body.finish
#print axioms JsProof.Test262.TryFinally.Body.invoke
#print axioms JsProof.Test262.TryFinally.Body.Called
#print axioms JsProof.Test262.TryFinally.invoke_iff
#print axioms JsProof.Test262.TryFinally.Body.prior
#print axioms JsProof.Test262.TryFinally.Body.out
#print axioms JsProof.Test262.TryFinally.Body.beforeCleanup
#print axioms JsProof.Test262.TryFinally.Body.after
#print axioms JsProof.Test262.TryFinally.Body.handled
#print axioms JsProof.Test262.TryFinally.Body.progress
#print axioms JsProof.Test262.TryFinally.Body.invoked
#print axioms JsProof.Test262.TryFinally.effects
#print axioms JsProof.Test262.TryFinally.Claim
#print axioms JsProof.Test262.TryFinally.Claim.check
#print axioms JsProof.Test262.TryFinally.Claim.Holds
#print axioms JsProof.Test262.TryFinally.claim_iff
#print axioms JsProof.Test262.TryFinally.Row
#print axioms JsProof.Test262.TryFinally.reset
#print axioms JsProof.Test262.TryFinally.Row.Matches
#print axioms JsProof.Test262.TryFinally.Row.counts
#print axioms JsProof.Test262.TryFinally.Row.checked
#print axioms JsProof.Test262.TryFinally.row_iff
#print axioms JsProof.Test262.TryFinally.Runs
#print axioms JsProof.Test262.TryFinally.rows
#print axioms JsProof.Test262.TryFinally.rows_iff
#print axioms JsProof.Test262.TryFinally.Program
#print axioms JsProof.Test262.TryFinally.check
#print axioms JsProof.Test262.TryFinally.Observed
#print axioms JsProof.Test262.TryFinally.check_iff
#print axioms JsProof.Test262.TryFinally.lex
#print axioms JsProof.Test262.TryFinally.initial
#print axioms JsProof.Test262.TryFinally.transfer
#print axioms JsProof.Test262.TryFinally.procedure
#print axioms JsProof.Test262.TryFinally.assertion
#print axioms JsProof.Test262.TryFinally.counter
#print axioms JsProof.Test262.TryFinally.readRow
#print axioms JsProof.Test262.TryFinally.others
#print axioms JsProof.Test262.TryFinally.parse
#print axioms JsProof.Test262.TryFinally.Pass
#print axioms JsProof.Test262.TryFinally.pass_both
#print axioms JsProof.Test262.TryFinally.replay
#print axioms JsProof.Test262.TryFinally.Tests.returnWins
#print axioms JsProof.Test262.TryFinally.Tests.throwsString
#print axioms JsProof.Test262.TryFinally.Tests.normalKeeps
#print axioms JsProof.Test262.TryFinally.Tests.normalThrows
#print axioms JsProof.Test262.TryFinally.Tests.falling
#print axioms JsProof.Test262.TryFinally.Tests.wrongCounter
#print axioms JsProof.Test262.TryFinally.Tests.lineAfterThrow
#print axioms JsProof.Test262.TryFinally.Tests.lineAfterReturn
#print axioms JsProof.Test262.TryFinally.Tests.noExtraInvocation
#print axioms JsProof.Test262.TryFinally.Tests.trailingCode
