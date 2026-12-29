import Test262PrototypeGlobals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeGlobals.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := PrototypeGlobals.lexAll s | none
  let c ← PrototypeGlobals.parse ts
  return PrototypeGlobals.check c

theorem wrong_owner : checked r#"Object.prototype.note=17;var proto=Function.prototype;assert.sameValue(proto.note,17);assert.sameValue(proto.hasOwnProperty("note"),true);assert.sameValue(proto.valueOf,Object.prototype.valueOf);"# = some false := by kernel_rfl
theorem wrong_arity : checked r#"var previous=this.Function;assert.sameValue(previous,Function);assert("bind" in Function.prototype);assert.sameValue(typeof Function.prototype.call,"function");assert.sameValue(Function.prototype.call.length,0);assert.sameValue(Function.prototype.apply.prototype,undefined);"# = some false := by kernel_rfl
theorem wrong_completion : checked r#"var uninit;try{assert.sameValue(Function.prototype(91,null,void 0,uninit),91);}catch(err){throw new Test262Error("unexpected"+err);}assert.throws(TypeError,function(){Object.prototype();});"# = some false := by kernel_rfl
theorem wrong_throw : checked r#"var uninit;try{assert.sameValue(Function.prototype(91,null,void 0,uninit),undefined);}catch(err){throw new Test262Error("unexpected"+err);}assert.throws(TypeError,function(){Function.prototype();});"# = some false := by kernel_rfl
theorem wrong_writable : checked r#"var info=Object.getOwnPropertyDescriptor(Object,"prototype");assert.sameValue(info.value,Object.prototype);assert.sameValue(info.configurable,false);assert.sameValue(info.writable,true);"# = some false := by kernel_rfl
theorem wrong_after : checked r#"var obj=Object.prototype;assert(Object.isExtensible(obj));assert.sameValue(Object.preventExtensions(obj),obj);assert.sameValue(Object.isExtensible(obj),true);"# = some false := by kernel_rfl
theorem wrong_tag : checked r#"var s=Object.prototype.toString();assert.sameValue(s,"[object Function]");assert.sameValue(Object.prototype.toString.call(Function),"[object Function]");assert(Function.prototype.isPrototypeOf(Object));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_owner
#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_arity
#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_completion
#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_throw
#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_writable
#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_after
#print axioms JsProof.Test262.PrototypeGlobals.Wrong.wrong_tag

end JsProof.Test262.PrototypeGlobals.Wrong
