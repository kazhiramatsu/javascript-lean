import Test262ShadowBase
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ShadowBase.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect .plain "assert.sameValue(typeof ShadowRealm,\"function\",\"kind\");var realm=new ShadowRealm();assert(realm instanceof ShadowRealm);assert.sameValue(Object.getPrototypeOf(realm),ShadowRealm.prototype,\"parent\");var otherRealm=new ShadowRealm();assert.notSameValue(realm,otherRealm,\"fresh\");" = some true := by kernel_rfl
example : inspect .plain "assert.sameValue(typeof ShadowRealm,\"function\",\"kind\");var realm=new ShadowRealm();assert(realm instanceof ShadowRealm);assert.sameValue(Object.getPrototypeOf(realm),ShadowRealm.prototype,\"parent\");var otherRealm=new ShadowRealm();assert.notSameValue(realm,realm,\"fresh\");" = none := by kernel_rfl
example : inspect .plain "assert.sameValue(typeof ShadowRealm,\"object\",\"kind\");var realm=new ShadowRealm();assert(realm instanceof ShadowRealm);assert.sameValue(Object.getPrototypeOf(realm),ShadowRealm.prototype,\"parent\");var otherRealm=new ShadowRealm();assert.notSameValue(realm,otherRealm,\"fresh\");" = some false := by kernel_rfl
example : inspect .ctor "assert.sameValue(typeof ShadowRealm,\"function\",\"kind\");assert(isConstructor(ShadowRealm));assert.sameValue(Object.getPrototypeOf(ShadowRealm),Function.prototype);new ShadowRealm();" = some true := by kernel_rfl
example : inspect .plain "assert.sameValue(typeof ShadowRealm,\"function\",\"kind\");assert(isConstructor(ShadowRealm));assert.sameValue(Object.getPrototypeOf(ShadowRealm),Function.prototype);new ShadowRealm();" = some false := by kernel_rfl
example : inspect .ctor "assert.sameValue(typeof ShadowRealm,\"function\",\"kind\");assert(isConstructor(ShadowRealm));assert.sameValue(Object.getPrototypeOf(ShadowRealm),Function.prototype);new ShadowRealm();42;" = none := by kernel_rfl
example : inspect .property "const realm=new ShadowRealm();assert(Object.isExtensible(realm));Object.defineProperty(realm,\"foo\",{configurable:true});assert(realm.hasOwnProperty(\"foo\"),\"added\");Object.defineProperty(realm,\"foo\",{value:\"barrier\",writable:true,configurable:true,enumerable:false,});verifyProperty(realm,\"foo\",{value:\"barrier\",writable:true,configurable:true,enumerable:false});" = some true := by kernel_rfl
example : inspect .property "const realm=new ShadowRealm();assert(Object.isExtensible(realm));Object.defineProperty(realm,\"foo\",{configurable:true});assert(realm.hasOwnProperty(\"foo\"),\"added\");Object.defineProperty(realm,\"foo\",{value:\"bad\",writable:true,configurable:true,enumerable:false,});verifyProperty(realm,\"foo\",{value:\"barrier\",writable:true,configurable:true,enumerable:false});" = some false := by kernel_rfl
example : inspect .property "const realm=new ShadowRealm();assert(Object.isExtensible(realm));Object.defineProperty(realm,\"bar\",{configurable:true});assert(realm.hasOwnProperty(\"foo\"),\"added\");Object.defineProperty(realm,\"foo\",{value:\"barrier\",writable:true,configurable:true,enumerable:false,});verifyProperty(realm,\"foo\",{value:\"barrier\",writable:true,configurable:true,enumerable:false});" = none := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype.importValue,\"length\",{value:2,enumerable:false,writable:false,configurable:true});" = some true := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype.importValue,\"length\",{value:1,enumerable:false,writable:false,configurable:true});" = some false := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype.importValue,\"length\",{value:3,enumerable:false,writable:false,configurable:true});" = none := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype,Symbol.toStringTag,{value:\"ShadowRealm\",enumerable:false,writable:false,configurable:true});" = some true := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype,\"Symbol.toStringTag\",{value:\"ShadowRealm\",enumerable:false,writable:false,configurable:true});" = some false := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype,\"evaluate\",{enumerable:false,writable:true,configurable:true,});" = some true := by kernel_rfl
example : inspect .property "verifyProperty(ShadowRealm.prototype,\"evaluate\",{enumerable:false,writable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect .plain "assert.sameValue(Object.getPrototypeOf(ShadowRealm.prototype.importValue),Function.prototype);" = some true := by kernel_rfl
example : inspect .plain "assert.sameValue(Object.getPrototypeOf(ShadowRealm.prototype.importValue),Object.prototype);" = some false := by kernel_rfl
example : inspect .plain "assert.sameValue(Object.isExtensible(ShadowRealm),false);" = some false := by kernel_rfl
example : inspect .plain "assert.sameValue(Object.isExtensible(ShadowRealm),true);" = some true := by kernel_rfl

end JsProof.Test262.ShadowBase.Tests

#print axioms JsProof.Test262.ShadowBase.V
#print axioms JsProof.Test262.ShadowBase.Store
#print axioms JsProof.Test262.ShadowBase.str
#print axioms JsProof.Test262.ShadowBase.num
#print axioms JsProof.Test262.ShadowBase.tag
#print axioms JsProof.Test262.ShadowBase.Site
#print axioms JsProof.Test262.ShadowBase.Site.id
#print axioms JsProof.Test262.ShadowBase.Site.callable
#print axioms JsProof.Test262.ShadowBase.Site.constructible
#print axioms JsProof.Test262.ShadowBase.hidden
#print axioms JsProof.Test262.ShadowBase.entry
#print axioms JsProof.Test262.ShadowBase.fn
#print axioms JsProof.Test262.ShadowBase.realm
#print axioms JsProof.Test262.ShadowBase.own
#print axioms JsProof.Test262.ShadowBase.member
#print axioms JsProof.Test262.ShadowBase.direct
#print axioms JsProof.Test262.ShadowBase.global_binding
#print axioms JsProof.Test262.ShadowBase.intrinsic
#print axioms JsProof.Test262.ShadowBase.methods
#print axioms JsProof.Test262.ShadowBase.instanceNode
#print axioms JsProof.Test262.ShadowBase.construct
#print axioms JsProof.Test262.ShadowBase.validate
#print axioms JsProof.Test262.ShadowBase.Born
#print axioms JsProof.Test262.ShadowBase.created
#print axioms JsProof.Test262.ShadowBase.unique_pair
#print axioms JsProof.Test262.ShadowBase.prototype_unbranded
#print axioms JsProof.Test262.ShadowBase.inherits
#print axioms JsProof.Test262.ShadowBase.Spec
#print axioms JsProof.Test262.ShadowBase.agrees
#print axioms JsProof.Test262.ShadowBase.trial
#print axioms JsProof.Test262.ShadowBase.inspect
#print axioms JsProof.Test262.ShadowBase.Probed
#print axioms JsProof.Test262.ShadowBase.agrees_iff
#print axioms JsProof.Test262.ShadowBase.inspect_iff
#print axioms JsProof.Test262.ShadowBase.fresh
#print axioms JsProof.Test262.ShadowBase.initial
#print axioms JsProof.Test262.ShadowBase.foo
#print axioms JsProof.Test262.ShadowBase.setup
#print axioms JsProof.Test262.ShadowBase.update
#print axioms JsProof.Test262.ShadowBase.inserted
#print axioms JsProof.Test262.ShadowBase.first
#print axioms JsProof.Test262.ShadowBase.changed
#print axioms JsProof.Test262.ShadowBase.added
#print axioms JsProof.Test262.ShadowBase.replaced
#print axioms JsProof.Test262.ShadowBase.Mode
#print axioms JsProof.Test262.ShadowBase.Program
#print axioms JsProof.Test262.ShadowBase.parent
#print axioms JsProof.Test262.ShadowBase.checkKind
#print axioms JsProof.Test262.ShadowBase.approved
#print axioms JsProof.Test262.ShadowBase.prototype
#print axioms JsProof.Test262.ShadowBase.Made
#print axioms JsProof.Test262.ShadowBase.Twice
#print axioms JsProof.Test262.ShadowBase.made_iff
#print axioms JsProof.Test262.ShadowBase.twice_iff
#print axioms JsProof.Test262.ShadowBase.Installed
#print axioms JsProof.Test262.ShadowBase.installed
#print axioms JsProof.Test262.ShadowBase.Observed
#print axioms JsProof.Test262.ShadowBase.approved_iff
#print axioms JsProof.Test262.ShadowBase.lex
#print axioms JsProof.Test262.ShadowBase.site
#print axioms JsProof.Test262.ShadowBase.key
#print axioms JsProof.Test262.ShadowBase.expectation
#print axioms JsProof.Test262.ShadowBase.field
#print axioms JsProof.Test262.ShadowBase.request
#print axioms JsProof.Test262.ShadowBase.descriptor
#print axioms JsProof.Test262.ShadowBase.install
#print axioms JsProof.Test262.ShadowBase.createdInstances
#print axioms JsProof.Test262.ShadowBase.constructorCase
#print axioms JsProof.Test262.ShadowBase.inheritCase
#print axioms JsProof.Test262.ShadowBase.extensible
#print axioms JsProof.Test262.ShadowBase.parse
#print axioms JsProof.Test262.ShadowBase.Pass
#print axioms JsProof.Test262.ShadowBase.verified
#print axioms JsProof.Test262.ShadowBase.Pass.replay
