import Test262SmTypedAccessor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedAccessor.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (parse []).map Program.needsRealm = none := by kernel_rfl
example : (Program.foreign 12).needsRealm = true := rfl
example : Across 4096 := across (by decide)
example : TypedArrayBrands.call {} tag .undef [] = some (.returned .undef) :=
  TypedArrayInstances.Getter.apply .tag rfl

example : inspect "let TypedArray=Object.getPrototypeOf(Float32Array.prototype).constructor;assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get.name,\"get [Symbol.toStringTag]\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get.name,\"get [Symbol.species]\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"buffer\").get.name,\"get buffer\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"length\").get.name,\"get length\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"byteOffset\").get.name,\"get byteOffset\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"byteLength\").get.name,\"get byteLength\");" = some true := by kernel_rfl
example : inspect "let TypedArray=Object.getPrototypeOf(Float32Array.prototype).constructor;assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get.name,\"get [Symbol.toStringTag]\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get.name,\"get [Symbol.species]\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"buffer\").get.name,\"get buffer\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"length\").get.name,\"get length\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"byteOffset\").get.name,\"get byteOffset\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"byteLength\").get.name,\"get length\");" = some false := by kernel_rfl
example : inspect "let TypedArray=Object.getPrototypeOf(Float32Array.prototype).constructor;" = none := by kernel_rfl
example : inspect "let TypedArray=Object.getPrototypeOf(Float32Array.prototype).constructor;assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"[Symbol.toStringTag]\").get.name,\"get [Symbol.toStringTag]\");" = none := by kernel_rfl
example : inspect "let TypedArray=Object.getPrototypeOf(Float32Array.prototype).constructor;assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.species).get.name,\"get [Symbol.species]\");" = none := by kernel_rfl
example : inspect "let TypedArray=Object.getPrototypeOf(Date.prototype).constructor;assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get.name,\"get [Symbol.toStringTag]\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get.name,\"get [Symbol.species]\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"buffer\").get.name,\"get buffer\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"length\").get.name,\"get length\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"byteOffset\").get.name,\"get byteOffset\");assert.sameValue(Object.getOwnPropertyDescriptor(TypedArray.prototype,\"byteLength\").get.name,\"get byteLength\");" = none := by kernel_rfl
example : inspect "const TypedArrayPrototype=Object.getPrototypeOf(Int8Array.prototype);const {get:toStringTag}=Object.getOwnPropertyDescriptor(TypedArrayPrototype,Symbol.toStringTag);const otherGlobal=$262.createRealm().global;for(let constructor of anyTypedArrayConstructors){let ta=new otherGlobal[constructor.name](17);assert.sameValue(toStringTag.call(ta),constructor.name);}" = some true := by kernel_rfl
example : inspect "const TypedArrayPrototype=Object.getPrototypeOf(Int8Array.prototype);const {get:toStringTag}=Object.getOwnPropertyDescriptor(TypedArrayPrototype,Symbol.toStringTag);const otherGlobal=$262.createRealm().global;for(let constructor of anyTypedArrayConstructors){let ta=new otherGlobal[constructor.name](4097);assert.sameValue(toStringTag.call(ta),constructor.name);}" = some false := by kernel_rfl
example : inspect "const TypedArrayPrototype=Object.getPrototypeOf(Int8Array.prototype);const {get:toStringTag}=Object.getOwnPropertyDescriptor(TypedArrayPrototype,Symbol.toStringTag);const otherGlobal=$262.createRealm().global;for(let constructor of anyTypedArrayConstructors){let ta=new globalThis[constructor.name](17);assert.sameValue(toStringTag.call(ta),constructor.name);}" = none := by kernel_rfl
example : inspect "const TypedArrayPrototype=Object.getPrototypeOf(Int8Array.prototype);const {get:toStringTag}=Object.getOwnPropertyDescriptor(TypedArrayPrototype,Symbol.toStringTag);const otherGlobal=$262.createRealm().global;for(let constructor of anyTypedArrayConstructors){let ta=new otherGlobal[constructor.name](17);assert.sameValue(toStringTag.call({}),constructor.name);}" = none := by kernel_rfl
example : inspect "const TypedArrayPrototype=Object.getPrototypeOf(Int8Array.prototype);const {get:toStringTag}=Object.getOwnPropertyDescriptor(TypedArrayPrototype,Symbol.toStringTag);const otherGlobal=$262.createRealm().global;for(let constructor of anyTypedArrayConstructors){let ta=new otherGlobal[constructor.name](17);assert.sameValue(toStringTag.call(ta),constructor.name);}new Object;" = none := by kernel_rfl

end JsProof.Test262.SmTypedAccessor.Tests

#print axioms JsProof.Test262.SmTypedAccessor.Roots
#print axioms JsProof.Test262.SmTypedAccessor.roots
#print axioms JsProof.Test262.SmTypedAccessor.Access
#print axioms JsProof.Test262.SmTypedAccessor.Access.owner
#print axioms JsProof.Test262.SmTypedAccessor.Access.member
#print axioms JsProof.Test262.SmTypedAccessor.Access.entry
#print axioms JsProof.Test262.SmTypedAccessor.Access.desc
#print axioms JsProof.Test262.SmTypedAccessor.Access.property
#print axioms JsProof.Test262.SmTypedAccessor.installed
#print axioms JsProof.Test262.SmTypedAccessor.fieldHeap
#print axioms JsProof.Test262.SmTypedAccessor.entries
#print axioms JsProof.Test262.SmTypedAccessor.Selected
#print axioms JsProof.Test262.SmTypedAccessor.selected
#print axioms JsProof.Test262.SmTypedAccessor.base
#print axioms JsProof.Test262.SmTypedAccessor.tagId
#print axioms JsProof.Test262.SmTypedAccessor.tag
#print axioms JsProof.Test262.SmTypedAccessor.active
#print axioms JsProof.Test262.SmTypedAccessor.applyTag
#print axioms JsProof.Test262.SmTypedAccessor.tag_at
#print axioms JsProof.Test262.SmTypedAccessor.tag_any
#print axioms JsProof.Test262.SmTypedAccessor.Reused
#print axioms JsProof.Test262.SmTypedAccessor.reuse
#print axioms JsProof.Test262.SmTypedAccessor.Across
#print axioms JsProof.Test262.SmTypedAccessor.across
#print axioms JsProof.Test262.SmTypedAccessor.lex
#print axioms JsProof.Test262.SmTypedAccessor.Claim
#print axioms JsProof.Test262.SmTypedAccessor.Program
#print axioms JsProof.Test262.SmTypedAccessor.Program.needsRealm
#print axioms JsProof.Test262.SmTypedAccessor.owner
#print axioms JsProof.Test262.SmTypedAccessor.assertion
#print axioms JsProof.Test262.SmTypedAccessor.more
#print axioms JsProof.Test262.SmTypedAccessor.names
#print axioms JsProof.Test262.SmTypedAccessor.foreign
#print axioms JsProof.Test262.SmTypedAccessor.parse
#print axioms JsProof.Test262.SmTypedAccessor.Claim.test
#print axioms JsProof.Test262.SmTypedAccessor.Claim.TrueName
#print axioms JsProof.Test262.SmTypedAccessor.Claim.test_iff
#print axioms JsProof.Test262.SmTypedAccessor.approved
#print axioms JsProof.Test262.SmTypedAccessor.Runs
#print axioms JsProof.Test262.SmTypedAccessor.approved_iff
#print axioms JsProof.Test262.SmTypedAccessor.Pass
#print axioms JsProof.Test262.SmTypedAccessor.verified
#print axioms JsProof.Test262.SmTypedAccessor.Pass.replay
