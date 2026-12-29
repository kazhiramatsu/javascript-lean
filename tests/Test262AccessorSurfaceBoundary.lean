import Test262AccessorSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AccessorSurface.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AccessorSurface.lexAll s | return false
  return (AccessorSurface.parse ts).isSome

theorem excluded_ambiguous : admitted r#"verifyProperty(Function.prototype[Symbol.hasInstance],"length",{enumerable:false,value:1,value:1,configurable:true,writable:false,});"# = false := by kernel_rfl
theorem excluded_string_key : admitted r#"verifyProperty(Function.prototype["[Symbol.hasInstance]"],"length",{enumerable:false,value:1,configurable:true,writable:false,});"# = false := by kernel_rfl
theorem excluded_foreign_species : admitted r#"var d=Object.getOwnPropertyDescriptor(RegExp,Symbol.species);assert.sameValue(typeof d.get,"function");assert.sameValue(d.set,undefined);verifyNotWritable(RegExp,Symbol.species,Symbol.species);verifyNotEnumerable(RegExp,Symbol.species);verifyConfigurable(ArrayBuffer,Symbol.species);"# = false := by kernel_rfl
theorem excluded_get_alias : admitted r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;verifyProperty(missing,"name",{enumerable:false,value:"get source",configurable:true,writable:false,});"# = false := by kernel_rfl
theorem excluded_different_probe : admitted r#"var d=Object.getOwnPropertyDescriptor(RegExp,Symbol.species);assert.sameValue(typeof d.get,"function");assert.sameValue(d.set,undefined);verifyNotWritable(RegExp,Symbol.species,Symbol.iterator);verifyNotEnumerable(RegExp,Symbol.species);verifyConfigurable(RegExp,Symbol.species);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var ArrayBuffer=Object.getOwnPropertyDescriptor(ArrayBuffer.prototype,"detached");verifyProperty(q.get,"length",{enumerable:false,value:0,configurable:true,writable:false,});"# = false := by kernel_rfl
theorem excluded_bad_operator : admitted r#"var get>Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;verifyProperty(get,"name",{enumerable:false,value:"get source",configurable:true,writable:false,});"# = false := by kernel_rfl
theorem excluded_added : admitted r#"var q=Object.getOwnPropertyDescriptor(ArrayBuffer.prototype,"detached");verifyProperty(q.get,"length",{enumerable:false,value:0,configurable:true,writable:false,});extra();"# = false := by kernel_rfl
theorem excluded_writable_accessor : admitted r#"var p=Object.getOwnPropertyDescriptor(SharedArrayBuffer.prototype,"maxByteLength");assert.sameValue(p.set,undefined);assert.sameValue(typeof p.get,"function");verifyProperty(SharedArrayBuffer.prototype,"maxByteLength",{configurable:true,writable:false,enumerable:false});"# = false := by kernel_rfl

#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_ambiguous
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_string_key
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_foreign_species
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_get_alias
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_different_probe
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_shadow
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_bad_operator
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_added
#print axioms JsProof.Test262.AccessorSurface.Boundary.excluded_writable_accessor

end JsProof.Test262.AccessorSurface.Boundary
