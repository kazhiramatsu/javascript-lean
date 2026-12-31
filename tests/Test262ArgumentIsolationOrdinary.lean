import Test262ArgumentIsolation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentIsolation.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentIsolation.lexAll s | none
  let c ← ArgumentIsolation.parse ts
  return ArgumentIsolation.check c

theorem linked : checked r#"var obj={}; function copy(a) { var o=arguments; a=9; return o; } assert.compareArray(copy(8),[9]);"# = some true := by kernel_rfl
theorem shared : checked r#"var obj={}; function keep(a) { "use strict"; a=6; return arguments; } assert.compareArray(keep(obj),[obj]);"# = some true := by kernel_rfl
theorem conditional : checked r#"var obj={}; function choice(x,y){ arguments[0]=5; assert.sameValue(x,5); return arguments[Math.random()?"0":0]; } assert.sameValue(choice(3),5);"# = some true := by kernel_rfl
theorem direct : checked r#"var obj={}; function run(code,p){ "use strict"; eval(code); return arguments; } assert.compareArray(run("arguments[0] = 17",8),[17,8]);"# = some true := by kernel_rfl
theorem nested : checked r#"var obj={}; function runInner(code,p){ "use strict"; function inner(){eval(code);} inner(); return arguments; } assert.compareArray(runInner("arguments[0] = 17",7),["arguments[0] = 17",7]);"# = some true := by kernel_rfl
theorem unused : checked r#"var obj={}; function skip(code,p){ "use strict"; function inner(p){eval(code);} return arguments; } assert.compareArray(skip("unexpected",9),["unexpected",9]);"# = some true := by kernel_rfl
theorem declaration : checked r#"var obj={}; function local(p){ "use strict"; function inner(){function p(){p=4;}p();}inner();return arguments;} assert.compareArray(local(2),[2]);"# = some true := by kernel_rfl
theorem completion : checked r#"var obj={}; function endValue(code){ "use strict"; return eval(code); } assert.sameValue(endValue("arguments[0] = 17; code"),"arguments[0] = 17; code");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.linked
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.shared
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.conditional
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.direct
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.nested
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.unused
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.declaration
#print axioms JsProof.Test262.ArgumentIsolation.Ordinary.completion

end JsProof.Test262.ArgumentIsolation.Ordinary
