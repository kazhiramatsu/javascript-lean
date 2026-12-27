import Test262PrimitiveDescriptor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrimitiveDescriptor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem values_dual : checked r#"assert.sameValue(Function.prototype.constructor,Function);verifyProperty(Function.prototype,"constructor",{value:Function,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem values_disagree : checked r#"assert.sameValue(Array.prototype.constructor,Map);verifyProperty(Array.prototype,"constructor",{value:Array,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem values_claim_wrong : checked r#"assert.sameValue(Symbol.prototype.constructor,Symbol);verifyProperty(Symbol.prototype,"constructor",{value:Object,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem values_dual_tag : checked r#"assert.sameValue(Reflect[Symbol.toStringTag],"Reflect");verifyProperty(Reflect,Symbol.toStringTag,{value:"Reflect",writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem values_wrong_tag : checked r#"assert.sameValue(BigInt.prototype[Symbol.toStringTag],"Number");verifyProperty(BigInt.prototype,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem values_new_map : checked r#"assert.sameValue(Map.prototype.constructor,Map);assert.sameValue((new Map()).constructor,Map);verifyProperty(Map.prototype,"constructor",{value:Map,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem values_new_wrong_map : checked r#"assert.sameValue(Map.prototype.constructor,Map);assert.sameValue((new Map()).constructor,Object);verifyProperty(Map.prototype,"constructor",{value:Map,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem values_new_weakmap : checked r#"assert.sameValue(WeakMap.prototype.constructor,WeakMap);assert.sameValue((new WeakMap()).constructor,WeakMap);verifyProperty(WeakMap.prototype,"constructor",{value:WeakMap,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem values_new_wrong_weakmap : checked r#"assert.sameValue(WeakMap.prototype.constructor,WeakMap);assert.sameValue((new WeakMap()).constructor,Object);verifyProperty(WeakMap.prototype,"constructor",{value:WeakMap,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem values_branch : checked r#"var ok=WeakRef.prototype.hasOwnProperty("constructor");if(ok){verifyProperty(WeakRef.prototype,"constructor",{value:WeakRef,writable:true,enumerable:false,configurable:true});}"# = some true := by kernel_rfl

theorem values_branch_wrong : checked r#"var ok=WeakRef.prototype.hasOwnProperty("constructor");if(ok){verifyProperty(WeakRef.prototype,"constructor",{value:WeakRef,writable:false,enumerable:false,configurable:true});}"# = some false := by kernel_rfl

theorem values_via_alias : checked r#"var proto = Object.getPrototypeOf(new Set());assert.sameValue(proto[Symbol.toStringTag],"Set");verifyProperty(proto,Symbol.toStringTag,{value:"Set",writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem values_alias_wrong : checked r#"var proto = Object.getPrototypeOf(new Set());assert.sameValue(proto[Symbol.toStringTag],"Set");verifyProperty(proto,Symbol.toStringTag,{value:"Map",writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

end JsProof.Test262.PrimitiveDescriptor.Controls

#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_dual
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_disagree
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_claim_wrong
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_dual_tag
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_wrong_tag
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_new_map
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_new_wrong_map
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_new_weakmap
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_new_wrong_weakmap
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_branch
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_branch_wrong
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_via_alias
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.values_alias_wrong
