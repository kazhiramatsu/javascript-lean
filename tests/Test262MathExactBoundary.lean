import Test262MathExact
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MathExact.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := MathExact.lexAll s | return false
  return (MathExact.parse ts).isSome

theorem excluded_shadow_math : admitted r#"var Math = 0; assert.sameValue(Math.floor(2),2);"# = false := by kernel_rfl
theorem excluded_increment : admitted r#"var a = 1; assert.sameValue(Math.max(++a),2);"# = false := by kernel_rfl
theorem excluded_effectful : admitted r#"assert.sameValue(Math.sign({ valueOf(){return 2;} }),1);"# = false := by kernel_rfl
theorem excluded_unread_tail : admitted r#"assert.sameValue(Math.abs(1), 1); Math.random();"# = false := by kernel_rfl
theorem excluded_split_calls : admitted r#"assert.sameValue(Math.abs(1),1) assert.sameValue(Math.abs(2),2);"# = false := by kernel_rfl
theorem excluded_dangling_operator : admitted r#"assert.sameValue(Math.abs(1+), 1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.MathExact.Boundary.excluded_shadow_math
#print axioms JsProof.Test262.MathExact.Boundary.excluded_increment
#print axioms JsProof.Test262.MathExact.Boundary.excluded_effectful
#print axioms JsProof.Test262.MathExact.Boundary.excluded_unread_tail
#print axioms JsProof.Test262.MathExact.Boundary.excluded_split_calls
#print axioms JsProof.Test262.MathExact.Boundary.excluded_dangling_operator

end JsProof.Test262.MathExact.Boundary
