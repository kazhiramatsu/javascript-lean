import Test262AccessorSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AccessorSurface.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AccessorSurface.lexAll s | none
  let c ← AccessorSurface.parse ts
  return AccessorSurface.check c

theorem wrong_name : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;verifyProperty(get,"name",{enumerable:false,value:"source",configurable:true,writable:false,});"# = some false := by kernel_rfl
theorem present_setter : checked r#"var d=Object.getOwnPropertyDescriptor(RegExp,Symbol.species);assert.sameValue(typeof d.get,"function");assert.sameValue(d.set,null);verifyNotWritable(RegExp,Symbol.species,Symbol.species);verifyNotEnumerable(RegExp,Symbol.species);verifyConfigurable(RegExp,Symbol.species);"# = some false := by kernel_rfl
theorem wrong_arity : checked r#"verifyProperty(Function.prototype[Symbol.hasInstance],"length",{enumerable:false,value:0,configurable:true,writable:false,});"# = some false := by kernel_rfl
theorem date_writable : checked r#"verifyProperty(Date.prototype,Symbol.toPrimitive,{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl
theorem wrong_attributes : checked r#"var p=Object.getOwnPropertyDescriptor(SharedArrayBuffer.prototype,"maxByteLength");assert.sameValue(p.set,undefined);assert.sameValue(typeof p.get,"function");verifyProperty(SharedArrayBuffer.prototype,"maxByteLength",{configurable:false,enumerable:false});"# = some false := by kernel_rfl
theorem wrong_type : checked r#"var p=Object.getOwnPropertyDescriptor(SharedArrayBuffer.prototype,"maxByteLength");assert.sameValue(p.set,undefined);assert.sameValue(typeof p.get,"object");verifyProperty(SharedArrayBuffer.prototype,"maxByteLength",{configurable:true,enumerable:false});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AccessorSurface.Wrong.wrong_name
#print axioms JsProof.Test262.AccessorSurface.Wrong.present_setter
#print axioms JsProof.Test262.AccessorSurface.Wrong.wrong_arity
#print axioms JsProof.Test262.AccessorSurface.Wrong.date_writable
#print axioms JsProof.Test262.AccessorSurface.Wrong.wrong_attributes
#print axioms JsProof.Test262.AccessorSurface.Wrong.wrong_type

end JsProof.Test262.AccessorSurface.Wrong
