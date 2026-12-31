import Test262ArgumentIsolation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentIsolation.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentIsolation.lexAll s | return false
  return (ArgumentIsolation.parse ts).isSome

theorem excluded_split_return : admitted r#"var obj={}; function keep(a) { "use strict"; a=6; return
arguments; } assert.compareArray(keep(obj),[obj]);"# = false := by kernel_rfl
theorem excluded_fake_directive : admitted r#"var obj={}; function keep(a) { "use\x20strict"; a=6; return arguments; } assert.compareArray(keep(obj),[obj]);"# = false := by kernel_rfl
theorem excluded_replaced : admitted r#"var obj={}; function copy(a) { var o=arguments; a=9; return o; } assert.compareArray(other(8),[9]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var obj={}; function Math(a) { var o=arguments; a=9; return o; } assert.compareArray(copy(8),[9]);"# = false := by kernel_rfl
theorem excluded_reused : admitted r#"var obj={}; function copy(a,a) { var o=arguments; a=9; return o; } assert.compareArray(copy(8),[9]);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var obj={}; function copy(a) {  a=9; return o; } assert.compareArray(copy(8),[9]);"# = false := by kernel_rfl
theorem excluded_random_name : admitted r#"var obj={}; function choice(x,y){ arguments[0]=5; assert.sameValue(x,5); return arguments[Date.now()?"0":0]; } assert.sameValue(choice(3),5);"# = false := by kernel_rfl
theorem excluded_random_index : admitted r#"var obj={}; function choice(x,y){ arguments[0]=5; assert.sameValue(x,5); return arguments[Math.random()?"1":0]; } assert.sameValue(choice(3),5);"# = false := by kernel_rfl
theorem excluded_bad_inner : admitted r#"var obj={}; function skip(code,p){ "use strict"; function inner(p){unknown(code);} return arguments; } assert.compareArray(skip("unexpected",9),["unexpected",9]);"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"var obj={}; function run(code,p){ "use strict"; (0,eval)(code); return arguments; } assert.compareArray(run("arguments[0] = 17",8),[17,8]);"# = false := by kernel_rfl
theorem excluded_conditional : admitted r#"var obj={}; function run(code,p){ "use strict"; eval?.(code); return arguments; } assert.compareArray(run("arguments[0] = 17",8),[17,8]);"# = false := by kernel_rfl
theorem excluded_spill : admitted r#"var obj={}; function endValue(code){ "use strict"; return
 eval(code); } assert.sameValue(endValue("arguments[0] = 17; code"),"arguments[0] = 17; code");"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_split_return
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_fake_directive
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_replaced
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_shadow
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_reused
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_missing
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_random_name
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_random_index
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_bad_inner
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_indirect
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_conditional
#print axioms JsProof.Test262.ArgumentIsolation.Boundary.excluded_spill

end JsProof.Test262.ArgumentIsolation.Boundary
