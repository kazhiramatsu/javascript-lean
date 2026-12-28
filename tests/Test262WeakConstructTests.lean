import Test262WeakConstruct
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakConstruct
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.WeakConstruct.reflected_sound
#print axioms JsProof.Test262.WeakConstruct.positive_sound
#print axioms JsProof.Test262.WeakConstruct.not_constructor
#print axioms JsProof.Test262.WeakConstruct.negative_sound
#print axioms JsProof.Test262.WeakConstruct.check
#print axioms JsProof.Test262.WeakConstruct.passBoth
#print axioms JsProof.Test262.WeakConstruct.lexAll
#print axioms JsProof.Test262.WeakConstruct.parse
#print axioms JsProof.Test262.WeakConstruct.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem positive_weak : accepted "assert.sameValue(isConstructor(WeakRef),true);new WeakRef(Symbol.iterator)" = true :=
  by kernel_rfl

theorem positive_final : accepted "assert.sameValue(isConstructor(FinalizationRegistry),true);new FinalizationRegistry(function(){});" = true :=
  by kernel_rfl

theorem negative_method : accepted "assert.sameValue(isConstructor(FinalizationRegistry.prototype.unregister),false);assert.throws(TypeError,()=>{let h=new FinalizationRegistry(()=>{});let k={};h.register(k);new h.unregister(k);});" = true :=
  by kernel_rfl

theorem wrong_answer : accepted "assert.sameValue(isConstructor(FinalizationRegistry.prototype.unregister),true);assert.throws(TypeError,()=>{let h=new FinalizationRegistry(()=>{});let k={};h.register(k);new h.unregister(k);});" = false :=
  by kernel_rfl

theorem wrong_arity : accepted "assert.sameValue(isConstructor(FinalizationRegistry.prototype.unregister),false);assert.throws(TypeError,()=>{let h=new FinalizationRegistry(()=>{});let k={};h.register();new h.unregister(k);});" = false :=
  by kernel_rfl

theorem wrong_name : accepted "assert.sameValue(isConstructor(FinalizationRegistry.prototype.unregister),false);assert.throws(TypeError,()=>{let h=new FinalizationRegistry(()=>{});let k={};h.register(k);new j.unregister(k);});" = false :=
  by kernel_rfl

theorem missing_new : accepted "assert.sameValue(isConstructor(FinalizationRegistry.prototype.unregister),false);assert.throws(TypeError,()=>{let h=new FinalizationRegistry(()=>{});let k={};h.register(k);h.unregister(k);});" = false :=
  by kernel_rfl

theorem invalid_target : accepted "assert.sameValue(isConstructor(WeakRef),true);new WeakRef(0)" = false :=
  by kernel_rfl

theorem mismatch : accepted "assert.sameValue(isConstructor(FinalizationRegistry),true);new WeakRef(function(){});" = false :=
  by kernel_rfl

theorem invalid_input : accepted "assert.sameValue(isConstructor(FinalizationRegistry),true);new FinalizationRegistry({});" = false :=
  by kernel_rfl

theorem trailing : accepted "assert.sameValue(isConstructor(FinalizationRegistry.prototype.unregister),false);assert.throws(TypeError,()=>{let h=new FinalizationRegistry(()=>{});let k={};h.register(k);new h.unregister(k);});extra();" = false :=
  by kernel_rfl
end JsProof.Test262.WeakConstruct
