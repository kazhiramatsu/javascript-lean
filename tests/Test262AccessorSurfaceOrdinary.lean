import Test262AccessorSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AccessorSurface.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AccessorSurface.lexAll s | none
  let c ← AccessorSurface.parse ts
  return AccessorSurface.check c

theorem getter_variable : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;verifyProperty(get,"name",{enumerable:false,value:"get source",configurable:true,writable:false,});"# = some true := by kernel_rfl
theorem same_species : checked r#"var d=Object.getOwnPropertyDescriptor(RegExp,Symbol.species);assert.sameValue(typeof d.get,"function");assert.sameValue(d.set,undefined);verifyNotWritable(RegExp,Symbol.species,Symbol.species);verifyNotEnumerable(RegExp,Symbol.species);verifyConfigurable(RegExp,Symbol.species);"# = some true := by kernel_rfl
theorem instance_arity : checked r#"verifyProperty(Function.prototype[Symbol.hasInstance],"length",{enumerable:false,value:1,configurable:true,writable:false,});"# = some true := by kernel_rfl
theorem date_key : checked r#"verifyProperty(Date.prototype,Symbol.toPrimitive,{writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl
theorem shared_accessor : checked r#"var p=Object.getOwnPropertyDescriptor(SharedArrayBuffer.prototype,"maxByteLength");assert.sameValue(p.set,undefined);assert.sameValue(typeof p.get,"function");verifyProperty(SharedArrayBuffer.prototype,"maxByteLength",{configurable:true,enumerable:false});"# = some true := by kernel_rfl
theorem detached_arity : checked r#"var q=Object.getOwnPropertyDescriptor(ArrayBuffer.prototype,"detached");verifyProperty(q.get,"length",{enumerable:false,value:0,configurable:true,writable:false,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AccessorSurface.Ordinary.getter_variable
#print axioms JsProof.Test262.AccessorSurface.Ordinary.same_species
#print axioms JsProof.Test262.AccessorSurface.Ordinary.instance_arity
#print axioms JsProof.Test262.AccessorSurface.Ordinary.date_key
#print axioms JsProof.Test262.AccessorSurface.Ordinary.shared_accessor
#print axioms JsProof.Test262.AccessorSurface.Ordinary.detached_arity

end JsProof.Test262.AccessorSurface.Ordinary
