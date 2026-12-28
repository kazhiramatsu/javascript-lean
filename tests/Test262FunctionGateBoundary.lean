import Test262FunctionGate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionGate.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionGate.lexAll s | return false
  return (FunctionGate.parse ts).isSome

theorem excluded_unknown_global : admitted r#"assert.throws(TypeError,function(){Uninitialized.call();});"# = false := by kernel_rfl
theorem excluded_built_in_shadow : admitted r#"function Object(){} var item=new Object(); item.bind=Function.prototype.bind; assert.throws(TypeError,function(){item.bind();});"# = false := by kernel_rfl
theorem excluded_incompatible_method : admitted r#"function Box(){} var item=new Box(); item.bind=Function.prototype.call; assert.throws(TypeError,function(){item.bind();});"# = false := by kernel_rfl
theorem excluded_alias_collision : admitted r#"Maker.prototype=Function.prototype; function Maker(){} var Maker=new Maker; assert.throws(TypeError,function(){Maker.bind();});"# = false := by kernel_rfl
theorem excluded_bad_owner : admitted r#"function Cell(){} Different.prototype=Function.prototype; var ref=new Cell; assert.sameValue(typeof ref.apply,"function"); try{ref.apply();throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = false := by kernel_rfl
theorem excluded_wrong_expected : admitted r#"assert.throws(RangeError,function(){Function.prototype.call.call(7,{});});assert.throws(TypeError,function(){Function.prototype.bind.call(false);});assert.throws(TypeError,function(){Function.prototype.apply.call(undefined, null);});"# = false := by kernel_rfl
theorem excluded_throw_gap : admitted r#"try{var Factory=Function("this.index=7;").bind; var x=new Factory();throw /*
*/ new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = false := by kernel_rfl
theorem excluded_unknown_alias : admitted r#"try{var Factory=Function("this.index=7;").bind; var x=new Unknown();throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = false := by kernel_rfl
theorem excluded_nontrivial_body : admitted r#"try{var res=new(Function("this.index=run()").apply);throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = false := by kernel_rfl
theorem excluded_trailing_effect : admitted r#"assert.throws(TypeError,function(){Function.prototype.call.call(7,{});});assert.throws(TypeError,function(){Function.prototype.bind.call(false);});assert.throws(TypeError,function(){Function.prototype.apply.call(undefined, null);}); missing()"# = false := by kernel_rfl
theorem excluded_caught_name : admitted r#"try{var sample=new Function.call;throw new Test262Error("unexpected success");}catch(fault){assert(unknown instanceof TypeError, "kind");}"# = false := by kernel_rfl
theorem excluded_new_invocation : admitted r#"try{var res=new(Function("this.index=3").apply());throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = false := by kernel_rfl

theorem excluded_catch_reserved : admitted r#"try{var sample=new Function.call;throw new Test262Error("unexpected success");}catch(TypeError){assert(TypeError instanceof TypeError, "kind");}"# = false := by kernel_rfl
theorem excluded_local_reserved : admitted r#"try{var Function=new Function.call;throw new Test262Error("unexpected success");}catch(fault){assert(fault instanceof TypeError, "kind");}"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_catch_reserved
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_local_reserved
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_unknown_global
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_built_in_shadow
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_incompatible_method
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_alias_collision
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_bad_owner
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_wrong_expected
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_throw_gap
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_unknown_alias
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_nontrivial_body
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_trailing_effect
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_caught_name
#print axioms JsProof.Test262.FunctionGate.Boundary.excluded_new_invocation

end JsProof.Test262.FunctionGate.Boundary
