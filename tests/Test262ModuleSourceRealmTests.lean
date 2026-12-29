import Test262ModuleSourceRealmProof
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRealm.Control

theorem arity : Pass true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource,'length',{value:0,writable:false,enumerable:false,configurable:true});"⟩] :=
  sound (by kernel_rfl)

theorem name : Pass true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource,'name',{value:'AbstractModuleSource',writable:false,enumerable:false,configurable:true});"⟩] :=
  sound (by kernel_rfl)

theorem frozen : Pass true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource,'prototype',{value:$262.AbstractModuleSource.prototype,writable:false,enumerable:false,configurable:false});"⟩] :=
  sound (by kernel_rfl)

theorem ctorSlot : Pass true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource.prototype,'constructor',{value:$262.AbstractModuleSource,writable:true,enumerable:false,configurable:true});"⟩] :=
  sound (by kernel_rfl)

theorem rejects : Pass false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.throws(TypeError,function(){new $262.AbstractModuleSource();});"⟩] :=
  sound (by kernel_rfl)

theorem ancestor : Pass false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.sameValue(Object.getPrototypeOf($262.AbstractModuleSource),Function.prototype);"⟩] :=
  sound (by kernel_rfl)

theorem prototypeParent : Pass false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');var proto=Object.getPrototypeOf($262.AbstractModuleSource.prototype);assert.sameValue(proto,Object.prototype);"⟩] :=
  sound (by kernel_rfl)

theorem tag : Pass true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource.prototype,Symbol.toStringTag,{enumerable:false,configurable:true,set:undefined,value:undefined,},{restore:true,});const ToStringTag=Object.getOwnPropertyDescriptor($262.AbstractModuleSource.prototype,Symbol.toStringTag).get;assert.sameValue(typeof ToStringTag,'function');assert.sameValue(ToStringTag.call(262),undefined);assert.sameValue(ToStringTag.call($262.AbstractModuleSource.prototype),undefined);"⟩] :=
  sound (by kernel_rfl)

theorem changedValue : check true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource,'length',{value:1,writable:false,enumerable:false,configurable:true});"⟩] = false := by kernel_rfl

theorem mutable : check true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource,'prototype',{value:$262.AbstractModuleSource.prototype,writable:true,enumerable:false,configurable:false});"⟩] = false := by kernel_rfl

theorem wrongOwner : check true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});"⟩] = false := by kernel_rfl

theorem wrongBrand : check true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource.prototype,Symbol.toStringTag,{enumerable:false,configurable:true,set:undefined,value:undefined,},{restore:true,});const ToStringTag=Object.getOwnPropertyDescriptor($262.AbstractModuleSource.prototype,Symbol.toStringTag).get;assert.sameValue(typeof ToStringTag,'function');assert.sameValue(ToStringTag.call(262),'WebAssembly.Module');assert.sameValue(ToStringTag.call($262.AbstractModuleSource.prototype),undefined);"⟩] = false := by kernel_rfl

theorem wrongException : check false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.throws(SyntaxError,function(){new $262.AbstractModuleSource();});"⟩] = false := by kernel_rfl

theorem wrongBase : check false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.sameValue(Object.getPrototypeOf($262.AbstractModuleSource),Object.prototype);"⟩] = false := by kernel_rfl

theorem deletes : check true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource.prototype,Symbol.toStringTag,{enumerable:false,configurable:true,set:undefined,value:undefined,},{restore:false,});const ToStringTag=Object.getOwnPropertyDescriptor($262.AbstractModuleSource.prototype,Symbol.toStringTag).get;assert.sameValue(typeof ToStringTag,'function');assert.sameValue(ToStringTag.call(262),undefined);assert.sameValue(ToStringTag.call($262.AbstractModuleSource.prototype),undefined);"⟩] = false := by kernel_rfl

theorem includes : check false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');verifyProperty($262.AbstractModuleSource,'length',{value:0,writable:false,enumerable:false,configurable:true});"⟩] = false := by kernel_rfl

theorem omitted : check true
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.throws(TypeError,function(){new $262.AbstractModuleSource();});"⟩] = false := by kernel_rfl

theorem changedType : check false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'object','type');assert.sameValue(Object.getPrototypeOf($262.AbstractModuleSource),Function.prototype);"⟩] = false := by kernel_rfl

theorem extra : check false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.sameValue(Object.getPrototypeOf($262.AbstractModuleSource),Function.prototype);throw 2;"⟩] = false := by kernel_rfl

theorem more : check false
    [⟨"./a.js","assert.sameValue(typeof $262.AbstractModuleSource,'function','type');assert.sameValue(Object.getPrototypeOf($262.AbstractModuleSource),Function.prototype);"⟩,⟨"./b.js",""⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleSourceRealm.Control

#print axioms JsProof.Test262.ModuleSourceRealm.never_constructs
#print axioms JsProof.Test262.ModuleSourceRealm.never_calls
#print axioms JsProof.Test262.ModuleSourceRealm.branded
#print axioms JsProof.Test262.ModuleSourceRealm.brand_iff
#print axioms JsProof.Test262.ModuleSourceRealm.host_binding
#print axioms JsProof.Test262.ModuleSourceRealm.inheritance
#print axioms JsProof.Test262.ModuleSourceRealm.inherited_tag
#print axioms JsProof.Test262.ModuleSourceRealm.Field.original
#print axioms JsProof.Test262.ModuleSourceRealm.Field.probed
#print axioms JsProof.Test262.ModuleSourceRealm.tag_probed
#print axioms JsProof.Test262.ModuleSourceRealm.Query.verified
#print axioms JsProof.Test262.ModuleSourceRealm.accepted
#print axioms JsProof.Test262.ModuleSourceRealm.sound
#print axioms JsProof.Test262.ModuleSourceRealm.Control.arity
#print axioms JsProof.Test262.ModuleSourceRealm.Control.name
#print axioms JsProof.Test262.ModuleSourceRealm.Control.frozen
#print axioms JsProof.Test262.ModuleSourceRealm.Control.ctorSlot
#print axioms JsProof.Test262.ModuleSourceRealm.Control.rejects
#print axioms JsProof.Test262.ModuleSourceRealm.Control.ancestor
#print axioms JsProof.Test262.ModuleSourceRealm.Control.prototypeParent
#print axioms JsProof.Test262.ModuleSourceRealm.Control.tag
#print axioms JsProof.Test262.ModuleSourceRealm.Control.changedValue
#print axioms JsProof.Test262.ModuleSourceRealm.Control.mutable
#print axioms JsProof.Test262.ModuleSourceRealm.Control.wrongOwner
#print axioms JsProof.Test262.ModuleSourceRealm.Control.wrongBrand
#print axioms JsProof.Test262.ModuleSourceRealm.Control.wrongException
#print axioms JsProof.Test262.ModuleSourceRealm.Control.wrongBase
#print axioms JsProof.Test262.ModuleSourceRealm.Control.deletes
#print axioms JsProof.Test262.ModuleSourceRealm.Control.includes
#print axioms JsProof.Test262.ModuleSourceRealm.Control.omitted
#print axioms JsProof.Test262.ModuleSourceRealm.Control.changedType
#print axioms JsProof.Test262.ModuleSourceRealm.Control.extra
#print axioms JsProof.Test262.ModuleSourceRealm.Control.more
