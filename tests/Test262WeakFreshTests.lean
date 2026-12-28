import Test262WeakFresh
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakFresh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.WeakFresh.exhausted
#print axioms JsProof.Test262.WeakFresh.own_empty
#print axioms JsProof.Test262.WeakFresh.no_visits
#print axioms JsProof.Test262.WeakFresh.start_vacant
#print axioms JsProof.Test262.WeakFresh.vacant_kept
#print axioms JsProof.Test262.WeakFresh.vacant_write
#print axioms JsProof.Test262.WeakFresh.vacant_step
#print axioms JsProof.Test262.WeakFresh.silent
#print axioms JsProof.Test262.WeakFresh.uncalled
#print axioms JsProof.Test262.WeakFresh.checked
#print axioms JsProof.Test262.WeakFresh.check
#print axioms JsProof.Test262.WeakFresh.passBoth
#print axioms JsProof.Test262.WeakFresh.lexAll
#print axioms JsProof.Test262.WeakFresh.parse
#print axioms JsProof.Test262.WeakFresh.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem control_plain : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);" = true :=
  by kernel_rfl

theorem control_poison : accepted "var d=function(){throw new Test262Error('called');};var h=new FinalizationRegistry(d);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),FinalizationRegistry.prototype);" = true :=
  by kernel_rfl

theorem control_quiet : accepted "var d=function(){};var h=new FinalizationRegistry(d);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),FinalizationRegistry.prototype);" = true :=
  by kernel_rfl

theorem control_omitted : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);" = false :=
  by kernel_rfl

theorem control_wrong_type : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),FinalizationRegistry.prototype);" = false :=
  by kernel_rfl

theorem control_key_identity : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let h of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);" = false :=
  by kernel_rfl

theorem control_missing_throw : accepted "var d=function(){return new Test262Error('called');};var h=new FinalizationRegistry(d);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),FinalizationRegistry.prototype);" = false :=
  by kernel_rfl

theorem control_bad_throw : accepted "var d=function(){throw/*\n*/new Test262Error('called');};var h=new FinalizationRegistry(d);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),FinalizationRegistry.prototype);" = false :=
  by kernel_rfl

theorem control_hidden_call : accepted "var d=function(){extra();throw new Test262Error('called');};var h=new FinalizationRegistry(d);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),FinalizationRegistry.prototype);" = false :=
  by kernel_rfl

theorem control_invalid_template : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item),x}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);" = false :=
  by kernel_rfl

theorem control_wrong_owner : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(a)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);" = false :=
  by kernel_rfl

theorem control_extra : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);call();" = false :=
  by kernel_rfl

theorem control_body : accepted "var a={};var h=new WeakRef(a);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(h)){assert(true,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);" = false :=
  by kernel_rfl

theorem control_wrong_receiver : accepted "var a={};var h=new WeakRef(h);assert.notSameValue(h,a);assert.sameValue(h instanceof WeakRef,true);for(let item of Object.getOwnPropertyNames(h)){assert(false,`key ${item}!`);}for(let item of Object.getOwnPropertySymbols(h)){assert(false,`unexpected ${String(item)}`);}assert.sameValue(Object.getPrototypeOf(h),WeakRef.prototype);" = false :=
  by kernel_rfl
end JsProof.Test262.WeakFresh
