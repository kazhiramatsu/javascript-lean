import Test262ArgumentIsolation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentIsolation.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentIsolation.lexAll s | none
  let c ← ArgumentIsolation.parse ts
  return ArgumentIsolation.check c

theorem linked_wrong : checked r#"var obj={}; function copy(a) { var o=arguments; a=9; return o; } assert.compareArray(copy(8),[8]);"# = some false := by kernel_rfl
theorem shared_wrong : checked r#"var obj={}; function keep(a) { "use strict"; a=6; return arguments; } assert.compareArray(keep(obj),[6]);"# = some false := by kernel_rfl
theorem conditional_wrong : checked r#"var obj={}; function choice(x,y){ arguments[0]=5; assert.sameValue(x,5); return arguments[Math.random()?"0":0]; } assert.sameValue(choice(3),3);"# = some false := by kernel_rfl
theorem direct_wrong : checked r#"var obj={}; function run(code,p){ "use strict"; eval(code); return arguments; } assert.compareArray(run("arguments[0] = 17",8),[17,7]);"# = some false := by kernel_rfl
theorem nested_wrong : checked r#"var obj={}; function runInner(code,p){ "use strict"; function inner(){eval(code);} inner(); return arguments; } assert.compareArray(runInner("arguments[0] = 17",7),[17,7]);"# = some false := by kernel_rfl
theorem completion_wrong : checked r#"var obj={}; function endValue(code){ "use strict"; return eval(code); } assert.sameValue(endValue("arguments[0] = 17; code"),17);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentIsolation.Wrong.linked_wrong
#print axioms JsProof.Test262.ArgumentIsolation.Wrong.shared_wrong
#print axioms JsProof.Test262.ArgumentIsolation.Wrong.conditional_wrong
#print axioms JsProof.Test262.ArgumentIsolation.Wrong.direct_wrong
#print axioms JsProof.Test262.ArgumentIsolation.Wrong.nested_wrong
#print axioms JsProof.Test262.ArgumentIsolation.Wrong.completion_wrong

end JsProof.Test262.ArgumentIsolation.Wrong
