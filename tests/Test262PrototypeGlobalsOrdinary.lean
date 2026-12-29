import Test262PrototypeGlobals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeGlobals.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := PrototypeGlobals.lexAll s | none
  let c ← PrototypeGlobals.parse ts
  return PrototypeGlobals.check c

theorem shared_path : checked r#"Object.prototype.note=17;var proto=Function.prototype;assert.sameValue(proto.note,17);assert.sameValue(proto.hasOwnProperty("note"),false);assert.sameValue(proto.valueOf,Object.prototype.valueOf);"# = some true := by kernel_rfl
theorem pristine_calls : checked r#"var uninit;try{assert.sameValue(Function.prototype(91,null,void 0,uninit),undefined);}catch(err){throw new Test262Error("unexpected"+err);}assert.throws(TypeError,function(){Object.prototype();});"# = some true := by kernel_rfl
theorem global_binding : checked r#"var previous=this.Function;assert.sameValue(previous,Function);assert("bind" in Function.prototype);assert.sameValue(typeof Function.prototype.call,"function");assert.sameValue(Function.prototype.call.length,1);assert.sameValue(Function.prototype.apply.prototype,undefined);"# = some true := by kernel_rfl
theorem exact_descriptor : checked r#"var info=Object.getOwnPropertyDescriptor(Object,"prototype");assert.sameValue(info.value,Object.prototype);assert.sameValue(info.configurable,false);assert.sameValue(info.writable,false);"# = some true := by kernel_rfl
theorem prevention : checked r#"var obj=Object.prototype;assert(Object.isExtensible(obj));assert.sameValue(Object.preventExtensions(obj),obj);assert.sameValue(Object.isExtensible(obj),false);"# = some true := by kernel_rfl
theorem object_tags : checked r#"var s=Object.prototype.toString();assert.sameValue(s,"[object Object]");assert.sameValue(Object.prototype.toString.call(Function),"[object Function]");assert(Function.prototype.isPrototypeOf(Object));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGlobals.Ordinary.shared_path
#print axioms JsProof.Test262.PrototypeGlobals.Ordinary.pristine_calls
#print axioms JsProof.Test262.PrototypeGlobals.Ordinary.global_binding
#print axioms JsProof.Test262.PrototypeGlobals.Ordinary.exact_descriptor
#print axioms JsProof.Test262.PrototypeGlobals.Ordinary.prevention
#print axioms JsProof.Test262.PrototypeGlobals.Ordinary.object_tags

end JsProof.Test262.PrototypeGlobals.Ordinary
