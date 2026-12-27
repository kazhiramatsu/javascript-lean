import Test262PrimitiveDescriptor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrimitiveDescriptor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unknown_key : accepted "verifyProperty(BigInt.prototype,\"toString\",{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem invalid_symbol : accepted "verifyProperty(Symbol.prototype,Symbol.iterator,{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem string_tag : accepted "verifyProperty(Map.prototype,\"Symbol.toStringTag\",{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem iterator_ctor : accepted "verifyProperty(Iterator.prototype,\"constructor\",{value:Iterator,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem iterator_tag : accepted "verifyProperty(Iterator.prototype,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_realm : accepted "verifyProperty(ShadowRealm.prototype,\"constructor\",{value:ShadowRealm,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem dispose : accepted "verifyProperty(DisposableStack.prototype,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem missing : accepted "verifyProperty(Date.prototype,\"constructor\",{value:Date,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem duplicate : accepted "verifyProperty(Array.prototype,\"constructor\",{value:Array,writable:true,enumerable:false,configurable:true,writable:true});" = false := by kernel_rfl

theorem accessor : accepted "verifyProperty(Date.prototype,\"constructor\",{value:Date,writable:true,enumerable:false,configurable:true,get:function(){}});" = false := by kernel_rfl

theorem computed : accepted "verifyProperty(Map.prototype,\"constructor\",{value:Map,writable:true,enumerable:false,configurable:true,[k]:false});" = false := by kernel_rfl

theorem ambient : accepted "var BigInt=Array;verifyProperty(BigInt.prototype,\"constructor\",{value:BigInt,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem irrelevant : accepted "assert.sameValue(Set.prototype.constructor,Set);verifyProperty(Map.prototype,\"constructor\",{value:Map,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem unrelated_guard : accepted "var ok=WeakRef.prototype.hasOwnProperty(\"constructor\");if(ok){verifyProperty(Array.prototype,\"constructor\",{value:Array,writable:true,enumerable:false,configurable:true});}" = false := by kernel_rfl

theorem wrong_guard : accepted "var ok=WeakRef.prototype.hasOwnProperty(\"constructor\");if(no){verifyProperty(WeakRef.prototype,\"constructor\",{value:WeakRef,writable:true,enumerable:false,configurable:true});}" = false := by kernel_rfl

theorem missing_alias : accepted "assert.sameValue(proto[Symbol.toStringTag],\"Set\");verifyProperty(proto,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem alias_collision : accepted "var Set = Object.getPrototypeOf(new Set());assert.sameValue(Set[Symbol.toStringTag],\"Set\");verifyProperty(Set,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow_helper : accepted "var verifyProperty=alert;verifyProperty(Date.prototype,\"constructor\",{value:Date,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem option_restore : accepted "verifyProperty(Date.prototype,\"constructor\",{value:Date,writable:true,enumerable:false,configurable:true},{restore:true});" = false := by kernel_rfl

theorem leftover : accepted "verifyProperty(Array.prototype,\"constructor\",{value:Array,writable:true,enumerable:false,configurable:true});alert();" = false := by kernel_rfl

end JsProof.Test262.PrimitiveDescriptor.Boundary

#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.unknown_key
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.invalid_symbol
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.string_tag
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.iterator_ctor
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.iterator_tag
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.shadow_realm
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.dispose
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.missing
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.duplicate
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.accessor
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.computed
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.ambient
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.irrelevant
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.unrelated_guard
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.wrong_guard
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.missing_alias
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.alias_collision
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.shadow_helper
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.option_restore
#print axioms JsProof.Test262.PrimitiveDescriptor.Boundary.leftover
