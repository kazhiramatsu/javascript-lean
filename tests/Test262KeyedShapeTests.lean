import Test262KeyedShape
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.KeyedShape.lexAll
#print axioms JsProof.Test262.KeyedShape.parse
#print axioms JsProof.Test262.KeyedShape.Program.both
#print axioms JsProof.Test262.KeyedShape.Program.helpers
#print axioms JsProof.Test262.KeyedShape.Program.constructors
#print axioms JsProof.Test262.KeyedShape.descriptorOf
#print axioms JsProof.Test262.KeyedShape.species_returns
#print axioms JsProof.Test262.KeyedShape.site
#print axioms JsProof.Test262.KeyedShape.alias
#print axioms JsProof.Test262.KeyedShape.verified
#print axioms JsProof.Test262.KeyedShape.species_stateless
#print axioms JsProof.Test262.KeyedShape.read_sound
#print axioms JsProof.Test262.KeyedShape.checked
#print axioms JsProof.Test262.KeyedShape.hidden
#print axioms JsProof.Test262.KeyedShape.visibleChecks
#print axioms JsProof.Test262.KeyedShape.metadata_sound
#print axioms JsProof.Test262.KeyedShape.named_sound
#print axioms JsProof.Test262.KeyedShape.returns
#print axioms JsProof.Test262.KeyedShape.claimed
#print axioms JsProof.Test262.KeyedShape.accessor
#print axioms JsProof.Test262.KeyedShape.aliased
#print axioms JsProof.Test262.KeyedShape.before_allocation
#print axioms JsProof.Test262.KeyedShape.ordinary_sound
#print axioms JsProof.Test262.KeyedShape.direct_sound
#print axioms JsProof.Test262.KeyedShape.reflected
#print axioms JsProof.Test262.KeyedShape.positive_sound
#print axioms JsProof.Test262.KeyedShape.standard_sound
#print axioms JsProof.Test262.KeyedShape.run_sound
#print axioms JsProof.Test262.KeyedShape.accept_sound
#print axioms JsProof.Test262.KeyedShape.unique_helper
#print axioms JsProof.Test262.KeyedShape.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem lengthControl : accepted "var desc=Object.getOwnPropertyDescriptor(Map,Symbol.species);verifyProperty(desc.get,'length',{value:0,writable:false,enumerable:false,configurable:true,});" Program.helpers = true :=
  by kernel_rfl

theorem wrongLengthControl : accepted "var desc=Object.getOwnPropertyDescriptor(Set.prototype,'size');verifyProperty(desc.get,'length',{value:1,writable:false,enumerable:false,configurable:true,});" Program.helpers = false :=
  by kernel_rfl

theorem nameControl : accepted "var desc=Object.getOwnPropertyDescriptor(Map.prototype,'size');verifyProperty(desc.get,'name',{value:'get size',writable:false,enumerable:false,configurable:true,});" Program.helpers = true :=
  by kernel_rfl

theorem wrongSlotControl : accepted "var desc=Object.getOwnPropertyDescriptor(Map,Symbol.species);verifyProperty(desc.get,'name',{value:'get size',writable:false,enumerable:false,configurable:true,});" Program.helpers = false :=
  by kernel_rfl

theorem speciesControl : accepted "var desc=Object.getOwnPropertyDescriptor(Set,Symbol.species);assert.sameValue(typeof desc.get,'function');assert.sameValue(desc.set,undefined);verifyNotWritable(Set,Symbol.species,Symbol.species);verifyNotEnumerable(Set,Symbol.species);verifyConfigurable(Set,Symbol.species);" Program.helpers = true :=
  by kernel_rfl

theorem attributesControl : accepted "var desc=Object.getOwnPropertyDescriptor(Map.prototype,'size');assert.sameValue(typeof desc.get,'function');assert.sameValue(typeof desc.set,'undefined');verifyNotEnumerable(Map.prototype,'size');verifyConfigurable(Map.prototype,'size');" Program.helpers = true :=
  by kernel_rfl

theorem wrongTargetControl : accepted "var desc=Object.getOwnPropertyDescriptor(Set.prototype,'size');assert.sameValue(typeof desc.get,'function');assert.sameValue(typeof desc.set,'undefined');verifyNotEnumerable(Set.prototype,'size');verifyConfigurable(Map.prototype,'size');" Program.helpers = false :=
  by kernel_rfl

theorem aliasKeysControl : accepted "assert.sameValue(Set.prototype[Symbol.iterator],Set.prototype.keys);verifyProperty(Set.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem wrongAliasControl : accepted "assert.sameValue(Map.prototype[Symbol.iterator],Map.prototype.values);verifyProperty(Map.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem aliasEntriesControl : accepted "assert.sameValue(Map.prototype[Symbol.iterator],Map.prototype.entries);verifyProperty(Map.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem returnsControl : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Set,Symbol.species).get;assert.sameValue(accessor.call(thisVal),thisVal);" Program.both = true :=
  by kernel_rfl

theorem wrongReceiverControl : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Map,Symbol.species).get;assert.sameValue(accessor.call(accessor),thisVal);" Program.both = false :=
  by kernel_rfl

theorem wrongGetterControl : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Set.prototype,'size').get;assert.sameValue(accessor.call(thisVal),thisVal);" Program.both = false :=
  by kernel_rfl

theorem actualNameControl : accepted "var desc=Object.getOwnPropertyDescriptor(Map,Symbol.species);assert.sameValue(desc.get.name,'get [Symbol.species]','name');" Program.both = true :=
  by kernel_rfl

theorem isCtorControl : accepted "assert.sameValue(isConstructor(WeakMap),true,'e');new WeakMap([]);" Program.constructors = true :=
  by kernel_rfl

theorem notCtorControl : accepted "assert.sameValue(isConstructor(Set.prototype[Symbol.iterator]),false,'e');assert.throws(TypeError,()=>{let m=new Set(null);new m[Symbol.iterator]();});" Program.constructors = true :=
  by kernel_rfl

theorem wrongCtorControl : accepted "assert.sameValue(isConstructor(Map.prototype[Symbol.iterator]),true,'e');assert.throws(TypeError,()=>{let m=new Map(null);new m[Symbol.iterator]();});" Program.constructors = false :=
  by kernel_rfl

theorem wrongHelperControl : accepted "assert.sameValue(isConstructor(WeakSet),true,'e');new WeakSet([]);" Program.both = false :=
  by kernel_rfl

theorem noNewControl : accepted "assert.throws(TypeError,function(){WeakSet(null);});assert.throws(TypeError,function(){WeakSet([]);});" Program.both = true :=
  by kernel_rfl

theorem callOnlyControl : accepted "assert.throws(TypeError,function(){Map();});assert.throws(TypeError,function(){Map;});" Program.both = false :=
  by kernel_rfl

theorem noAliasControl : accepted "assert.sameValue(WeakMap.prototype[Symbol.iterator],WeakMap.prototype.entries);verifyProperty(WeakMap.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem noTrailingControl : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Map,Symbol.species).get;assert.sameValue(accessor.call(thisVal),thisVal);var x=0;" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedShape
