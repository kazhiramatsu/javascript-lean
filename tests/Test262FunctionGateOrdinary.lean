import Test262FunctionGate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionGate.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionGate.lexAll s | none
  let c ← FunctionGate.parse ts
  return FunctionGate.check false c

theorem copied_bind : checked r#"function Box(){} var item=new Box(); item.bind=Function.prototype.bind; assert.throws(TypeError,function(){item.bind();});"# = some true := by kernel_rfl
theorem hoisted_factory : checked r#"Maker.prototype=Function.prototype; function Maker(){} var node=new Maker; assert.throws(TypeError,function(){node.bind();});"# = some true := by kernel_rfl
theorem borrowed : checked r#"assert.throws(TypeError,function(){Function.prototype.call.call(7,{});});assert.throws(TypeError,function(){Function.prototype.bind.call(false);});assert.throws(TypeError,function(){Function.prototype.apply.call(undefined, null);});"# = some true := by kernel_rfl
theorem absent : checked r#"assert.throws(TypeError,function(){JSON.call();});"# = some true := by kernel_rfl
theorem invalid_list : checked r#"function task(){} assert.throws(TypeError,function(){task.apply(null,Symbol());}); assert.throws(TypeError,function(){task.apply(null,NaN);}); assert.throws(TypeError,function(){task.apply(null,"values");});"# = some true := by kernel_rfl
theorem factory_member : checked r#"function Cell(){} Cell.prototype=Function.prototype; var ref=new Cell; assert.sameValue(typeof ref.apply,"function"); try{ref.apply();throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = some true := by kernel_rfl
theorem builtin_constructor : checked r#"try{var sample=new Function.call;throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = some true := by kernel_rfl
theorem null_list_ok : checked r#"function step(){} assert.throws(TypeError,function(){step.apply(null,null);});"# = some false := by kernel_rfl
theorem active_call : checked r#"function visit(){} assert.throws(TypeError,function(){visit.call({});});"# = some false := by kernel_rfl
theorem wrong_type : checked r#"function Build(){} Build.prototype=Function.prototype; var data=new Build(); assert.sameValue(typeof data.bind,"object"); assert.throws(TypeError,function(){data.bind();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionGate.Ordinary.copied_bind
#print axioms JsProof.Test262.FunctionGate.Ordinary.hoisted_factory
#print axioms JsProof.Test262.FunctionGate.Ordinary.borrowed
#print axioms JsProof.Test262.FunctionGate.Ordinary.absent
#print axioms JsProof.Test262.FunctionGate.Ordinary.invalid_list
#print axioms JsProof.Test262.FunctionGate.Ordinary.factory_member
#print axioms JsProof.Test262.FunctionGate.Ordinary.builtin_constructor
#print axioms JsProof.Test262.FunctionGate.Ordinary.null_list_ok
#print axioms JsProof.Test262.FunctionGate.Ordinary.active_call
#print axioms JsProof.Test262.FunctionGate.Ordinary.wrong_type

end JsProof.Test262.FunctionGate.Ordinary
