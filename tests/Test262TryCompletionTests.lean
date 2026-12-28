import Test262TryCompletion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryCompletion.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def sample (body work transfer endCode want : String) :=
  "assert.sameValue(eval('8;do{9;try{" ++ body ++ "}catch(e){-1}finally{" ++ work ++
    transfer ++ ";2};-6}while(false);" ++ endCode ++ "')," ++ want ++ ");"

theorem captured : accepted (sample "[].x.x" "7;" "continue" "" "7") = true := by kernel_rfl
theorem empty : accepted (sample "4" "" "break" "" "undefined") = true := by kernel_rfl
theorem cannotLeak : accepted (sample "4" "" "break" "" "9") = false := by kernel_rfl
theorem missedThrow : accepted (sample "[].x.x" "7;" "break" "" "-1") = false := by kernel_rfl
theorem neverRan : accepted (sample "4" "" "continue" "" "-6") = false := by kernel_rfl
theorem wrongOperand : accepted (sample "[].x" "7;" "continue" "" "7") = false := by kernel_rfl
theorem invalidTransfer : accepted (sample "4" "" "return" "" "undefined") = false := by kernel_rfl
theorem innerSuffix : accepted (sample "4" "" "break" "3;" "undefined") = false := by kernel_rfl
theorem outerSuffix : accepted (sample "4" "" "break" "" "undefined" ++ "3;") = false := by kernel_rfl

end JsProof.Test262.TryCompletion.Tests

#print axioms JsProof.Test262.TryCompletion.hooks
#print axioms JsProof.Test262.TryCompletion.base
#print axioms JsProof.Test262.TryCompletion.array
#print axioms JsProof.Test262.TryCompletion.h
#print axioms JsProof.Test262.TryCompletion.xKey
#print axioms JsProof.Test262.TryCompletion.read
#print axioms JsProof.Test262.TryCompletion.twice
#print axioms JsProof.Test262.TryCompletion.fails
#print axioms JsProof.Test262.TryCompletion.State
#print axioms JsProof.Test262.TryCompletion.Action
#print axioms JsProof.Test262.TryCompletion.sequence
#print axioms JsProof.Test262.TryCompletion.abrupt_skips
#print axioms JsProof.Test262.TryCompletion.Attempt
#print axioms JsProof.Test262.TryCompletion.Attempt.catches
#print axioms JsProof.Test262.TryCompletion.attempt
#print axioms JsProof.Test262.TryCompletion.handler
#print axioms JsProof.Test262.TryCompletion.Transfer
#print axioms JsProof.Test262.TryCompletion.Transfer.raw
#print axioms JsProof.Test262.TryCompletion.Transfer.confirms
#print axioms JsProof.Test262.TryCompletion.jump
#print axioms JsProof.Test262.TryCompletion.dead
#print axioms JsProof.Test262.TryCompletion.Script
#print axioms JsProof.Test262.TryCompletion.beforeJump
#print axioms JsProof.Test262.TryCompletion.Script.cleanup
#print axioms JsProof.Test262.TryCompletion.jumps
#print axioms JsProof.Test262.TryCompletion.Script.answer
#print axioms JsProof.Test262.TryCompletion.Script.exit
#print axioms JsProof.Test262.TryCompletion.Script.finalState
#print axioms JsProof.Test262.TryCompletion.Script.protectedBody
#print axioms JsProof.Test262.TryCompletion.filled
#print axioms JsProof.Test262.TryCompletion.protected_flow
#print axioms JsProof.Test262.TryCompletion.Script.block
#print axioms JsProof.Test262.TryCompletion.exits
#print axioms JsProof.Test262.TryCompletion.Script.loop
#print axioms JsProof.Test262.TryCompletion.Script.out
#print axioms JsProof.Test262.TryCompletion.count
#print axioms JsProof.Test262.TryCompletion.budget
#print axioms JsProof.Test262.TryCompletion.Script.run
#print axioms JsProof.Test262.TryCompletion.result
#print axioms JsProof.Test262.TryCompletion.no_leak
#print axioms JsProof.Test262.TryCompletion.number
#print axioms JsProof.Test262.TryCompletion.expected
#print axioms JsProof.Test262.TryCompletion.attemptBody
#print axioms JsProof.Test262.TryCompletion.transfer
#print axioms JsProof.Test262.TryCompletion.carried
#print axioms JsProof.Test262.TryCompletion.rest
#print axioms JsProof.Test262.TryCompletion.inner
#print axioms JsProof.Test262.TryCompletion.Probe
#print axioms JsProof.Test262.TryCompletion.lex
#print axioms JsProof.Test262.TryCompletion.Program
#print axioms JsProof.Test262.TryCompletion.one
#print axioms JsProof.Test262.TryCompletion.tail
#print axioms JsProof.Test262.TryCompletion.parse
#print axioms JsProof.Test262.TryCompletion.decoded
#print axioms JsProof.Test262.TryCompletion.Probe.evaluate
#print axioms JsProof.Test262.TryCompletion.Probe.Checked
#print axioms JsProof.Test262.TryCompletion.evaluate_iff
#print axioms JsProof.Test262.TryCompletion.Probe.Checked.exact
#print axioms JsProof.Test262.TryCompletion.check
#print axioms JsProof.Test262.TryCompletion.Observed
#print axioms JsProof.Test262.TryCompletion.check_iff
#print axioms JsProof.Test262.TryCompletion.Pass
#print axioms JsProof.Test262.TryCompletion.pass_both
#print axioms JsProof.Test262.TryCompletion.replay
#print axioms JsProof.Test262.TryCompletion.Tests.captured
#print axioms JsProof.Test262.TryCompletion.Tests.empty
#print axioms JsProof.Test262.TryCompletion.Tests.cannotLeak
#print axioms JsProof.Test262.TryCompletion.Tests.missedThrow
#print axioms JsProof.Test262.TryCompletion.Tests.neverRan
#print axioms JsProof.Test262.TryCompletion.Tests.wrongOperand
#print axioms JsProof.Test262.TryCompletion.Tests.invalidTransfer
#print axioms JsProof.Test262.TryCompletion.Tests.innerSuffix
#print axioms JsProof.Test262.TryCompletion.Tests.outerSuffix
