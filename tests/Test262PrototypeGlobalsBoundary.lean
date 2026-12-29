import Test262PrototypeGlobals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeGlobals.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := PrototypeGlobals.lexAll s | return false
  return (PrototypeGlobals.parse ts).isSome

theorem excluded_line_break : admitted "var uninit;try{assert.sameValue(Function.prototype(91,null,void 0,uninit),undefined);}catch(err){throw\r\nnew Test262Error(\"unexpected\"+err);}assert.throws(TypeError,function(){Object.prototype();});" = false := by kernel_rfl
theorem excluded_harness_name : admitted r#"var assert=this.Function;assert.sameValue(assert,Function);assert("bind" in Function.prototype);assert.sameValue(typeof Function.prototype.call,"function");assert.sameValue(Function.prototype.call.length,1);assert.sameValue(Function.prototype.apply.prototype,undefined);"# = false := by kernel_rfl
theorem excluded_constructor_name : admitted r#"var Function=this.Function;assert.sameValue(Function,Function);assert("bind" in Function.prototype);assert.sameValue(typeof Function.prototype.call,"function");assert.sameValue(Function.prototype.call.length,1);assert.sameValue(Function.prototype.apply.prototype,undefined);"# = false := by kernel_rfl
theorem excluded_missing_assertion : admitted r#"var uninit;try{assert.loose(Function.prototype(91,null,void 0,uninit),undefined);}catch(err){throw new Test262Error("unexpected"+err);}assert.throws(TypeError,function(){Object.prototype();});"# = false := by kernel_rfl
theorem excluded_invalid_handler : admitted r#"var uninit;try{assert.sameValue(Function.prototype(91,null,void 0,uninit),undefined);}catch(err){throw new Test262Error("unexpected"+foreign);}assert.throws(TypeError,function(){Object.prototype();});"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"Object.prototype['note']=17;var proto=Function.prototype;assert.sameValue(proto.note,17);assert.sameValue(proto.hasOwnProperty("note"),false);assert.sameValue(proto.valueOf,Object.prototype.valueOf);"# = false := by kernel_rfl
theorem excluded_shadowed_this : admitted r#"var previous=this.alias;assert.sameValue(previous,Function);assert("bind" in Function.prototype);assert.sameValue(typeof Function.prototype.call,"function");assert.sameValue(Function.prototype.call.length,1);assert.sameValue(Function.prototype.apply.prototype,undefined);"# = false := by kernel_rfl
theorem excluded_unexpected_tail : admitted r#"var obj=Object.prototype;assert(Object.isExtensible(obj));assert.sameValue(Object.preventExtensions(obj),obj);assert.sameValue(Object.isExtensible(obj),false);void 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_line_break
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_harness_name
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_constructor_name
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_missing_assertion
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_invalid_handler
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_computed
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_shadowed_this
#print axioms JsProof.Test262.PrototypeGlobals.Boundary.excluded_unexpected_tail

end JsProof.Test262.PrototypeGlobals.Boundary
