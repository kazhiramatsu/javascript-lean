import Test262FunctionGate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionGate.Dynamic

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionGate.lexAll s | none
  let c ← FunctionGate.parse ts
  return FunctionGate.check true c

theorem created : checked r#"var fn = Function(); function Make(){} Make.prototype=fn; var obj=new Make; assert.sameValue(typeof obj.call,"function"); try{obj.call();throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = some true := by kernel_rfl
theorem nested : checked r#"try{var res=new(Function("this.index=3").apply);throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = some true := by kernel_rfl
theorem by_alias : checked r#"try{var Factory=Function("this.index=7;").bind; var x=new Factory();throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = some true := by kernel_rfl
theorem callable_parent : checked r#"var fn=Function(); function Make(){} Make.prototype=fn; var obj=new Make; assert.sameValue(typeof obj.apply,"undefined"); assert.throws(TypeError,function(){obj.bind();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionGate.Dynamic.created
#print axioms JsProof.Test262.FunctionGate.Dynamic.nested
#print axioms JsProof.Test262.FunctionGate.Dynamic.by_alias
#print axioms JsProof.Test262.FunctionGate.Dynamic.callable_parent

end JsProof.Test262.FunctionGate.Dynamic
