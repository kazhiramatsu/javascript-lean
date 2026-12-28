import Test262JumpSum
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpSum.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def scriptText (limit branch expected : String) :=
  "var sum=0;for(var i=1;i<=" ++ limit ++ ";i++){if(" ++ branch ++
    "sum+=i;}assert.sameValue(sum," ++ expected ++ ",'test');"

example : accepted (scriptText "8" "i===4){break\n;}" "6") = true := by kernel_rfl
example : accepted (scriptText "8" "true)continue\n;else{}" "6") = false := by kernel_rfl
example : accepted (scriptText "8" "true)continue\n;else{}" "0") = true := by kernel_rfl
example : accepted (scriptText "8" "i===1){break;}" "0") = true := by kernel_rfl
example : accepted (scriptText "8" "i===8){break;}" "28") = true := by kernel_rfl
example : accepted (scriptText "8" "i===9){break;}" "36") = false := by kernel_rfl
example : accepted (scriptText "8" "i===0){break;}" "36") = false := by kernel_rfl
example : accepted (scriptText "8" "i===3){continue;}" "3") = false := by kernel_rfl
example : accepted (scriptText "8" "i===3){break outer;}" "3") = false := by kernel_rfl
example : accepted (scriptText "0" "true)continue;else{}" "0") = true := by kernel_rfl
example : accepted (scriptText "9007199254740991" "true)continue;else{}" "0") = true := by kernel_rfl
example : accepted (scriptText "200000000" "i===200000000){break;}" "1") = false := by kernel_rfl
example : triangle 65536 = 2147516416 := by kernel_rfl
example : output ⟨8,.stopAfter 4,10,[]⟩ = ⟨5,10⟩ := by kernel_rfl
example : output ⟨8,.skipAll,0,[]⟩ = ⟨9,0⟩ := by kernel_rfl

end JsProof.Test262.JumpSum.Tests

#print axioms JsProof.Test262.JumpSum.triangle
#print axioms JsProof.Test262.JumpSum.successor
#print axioms JsProof.Test262.JumpSum.monotone
#print axioms JsProof.Test262.JumpSum.exact_step
#print axioms JsProof.Test262.JumpSum.Mode
#print axioms JsProof.Test262.JumpSum.State
#print axioms JsProof.Test262.JumpSum.sums
#print axioms JsProof.Test262.JumpSum.skipped
#print axioms JsProof.Test262.JumpSum.test
#print axioms JsProof.Test262.JumpSum.action
#print axioms JsProof.Test262.JumpSum.body
#print axioms JsProof.Test262.JumpSum.machine
#print axioms JsProof.Test262.JumpSum.enter
#print axioms JsProof.Test262.JumpSum.stop_effect
#print axioms JsProof.Test262.JumpSum.before_break
#print axioms JsProof.Test262.JumpSum.advanced
#print axioms JsProof.Test262.JumpSum.prior
#print axioms JsProof.Test262.JumpSum.continued
#print axioms JsProof.Test262.JumpSum.Program
#print axioms JsProof.Test262.JumpSum.output
#print axioms JsProof.Test262.JumpSum.terms
#print axioms JsProof.Test262.JumpSum.Safe
#print axioms JsProof.Test262.JumpSum.certificate
#print axioms JsProof.Test262.JumpSum.full
#print axioms JsProof.Test262.JumpSum.compare
#print axioms JsProof.Test262.JumpSum.check
#print axioms JsProof.Test262.JumpSum.Observed
#print axioms JsProof.Test262.JumpSum.agrees
#print axioms JsProof.Test262.JumpSum.check_iff
#print axioms JsProof.Test262.JumpSum.wrong_sum
#print axioms JsProof.Test262.JumpSum.lex
#print axioms JsProof.Test262.JumpSum.mode
#print axioms JsProof.Test262.JumpSum.parse
#print axioms JsProof.Test262.JumpSum.Pass
#print axioms JsProof.Test262.JumpSum.pass_both
#print axioms JsProof.Test262.JumpSum.replay
