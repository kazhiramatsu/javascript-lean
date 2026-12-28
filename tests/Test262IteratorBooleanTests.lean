import Test262IteratorBoolean
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBoolean
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorBoolean.boxed
#print axioms JsProof.Test262.IteratorBoolean.length_absent
#print axioms JsProof.Test262.IteratorBoolean.zero
#print axioms JsProof.Test262.IteratorBoolean.ordinary
#print axioms JsProof.Test262.IteratorBoolean.new_array
#print axioms JsProof.Test262.IteratorBoolean.prepared
#print axioms JsProof.Test262.IteratorBoolean.no_calls
#print axioms JsProof.Test262.IteratorBoolean.seed_kept
#print axioms JsProof.Test262.IteratorBoolean.store_length
#print axioms JsProof.Test262.IteratorBoolean.cut_trace
#print axioms JsProof.Test262.IteratorBoolean.flattened
#print axioms JsProof.Test262.IteratorBoolean.flatten_iff
#print axioms JsProof.Test262.IteratorBoolean.invoked
#print axioms JsProof.Test262.IteratorBoolean.empty_observed
#print axioms JsProof.Test262.IteratorBoolean.checked_iff
#print axioms JsProof.Test262.IteratorBoolean.run_iff
#print axioms JsProof.Test262.IteratorBoolean.Complete.unique
#print axioms JsProof.Test262.IteratorBoolean.accept_iff
#print axioms JsProof.Test262.IteratorBoolean.passBoth
#print axioms JsProof.Test262.IteratorBoolean.lexAll
#print axioms JsProof.Test262.IteratorBoolean.parse
#print axioms JsProof.Test262.IteratorBoolean.Program.both
#print axioms JsProof.Test262.IteratorBoolean.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem quantified : accepted "assert.sameValue(Array.prototype.every.call(false,()=>{}),true);assert.sameValue(Array.prototype.some.call(true,()=>{}),false);" Program.both = true :=
  by kernel_rfl

theorem ends : accepted "assert.sameValue(Array.prototype.find.call(true,()=>{}),undefined);assert.sameValue(Array.prototype.findLast.call(false,()=>{}),undefined);" Program.both = true :=
  by kernel_rfl

theorem indices : accepted "assert.sameValue(Array.prototype.findIndex.call(false,()=>{}),-1);assert.sameValue(Array.prototype.findLastIndex.call(true,()=>{}),-1);" Program.both = true :=
  by kernel_rfl

theorem seeds : accepted "assert.sameValue(Array.prototype.reduce.call(true,()=>{},0),0);assert.sameValue(Array.prototype.reduceRight.call(false,()=>{},null),null);" Program.both = true :=
  by kernel_rfl

theorem effect : accepted "assert.sameValue(Array.prototype.forEach.call(true,()=>{}),undefined);assert.sameValue(Array.prototype.reduce.call(true,()=>{},12),12);" Program.both = true :=
  by kernel_rfl

theorem copies : accepted "assert.compareArray(Array.prototype.map.call(true,()=>{}),[]);assert.compareArray(Array.prototype.filter.call(false,()=>{}),[]);" Program.helpers = true :=
  by kernel_rfl

theorem flattened_pair : accepted "assert.compareArray(Array.prototype.flat.call(true),[]);assert.compareArray(Array.prototype.flatMap.call(false,()=>{}),[]);" Program.helpers = true :=
  by kernel_rfl

theorem cuts : accepted "assert.compareArray(Array.prototype.splice.call(false),[]);assert.compareArray(Array.prototype.slice.call(true),[]);" Program.helpers = true :=
  by kernel_rfl

theorem wrong_quantifier : accepted "assert.sameValue(Array.prototype.every.call(false,()=>{}),false);assert.sameValue(Array.prototype.some.call(true,()=>{}),false);" Program.both = false :=
  by kernel_rfl

theorem wrong_zero : accepted "assert.sameValue(Array.prototype.reduce.call(true,()=>{},-0),0);assert.sameValue(Array.prototype.reduceRight.call(false,()=>{},null),null);" Program.both = false :=
  by kernel_rfl

theorem wrong_array : accepted "assert.compareArray(Array.prototype.map.call(true,()=>{}),[1]);assert.compareArray(Array.prototype.filter.call(false,()=>{}),[]);" Program.helpers = false :=
  by kernel_rfl

theorem missing_helper : accepted "assert.compareArray(Array.prototype.splice.call(false),[]);assert.compareArray(Array.prototype.slice.call(true),[]);" Program.both = false :=
  by kernel_rfl

theorem arrow_break : accepted "assert.sameValue(Array.prototype.every.call(false,()\n=>{}),true);assert.sameValue(Array.prototype.some.call(true,()=>{}),false);" Program.both = false :=
  by kernel_rfl

theorem line_comment : accepted "assert.sameValue(Array.prototype.find.call(true,()/*\n*/=>{}),undefined);assert.sameValue(Array.prototype.findLast.call(false,()=>{}),undefined);" Program.both = false :=
  by kernel_rfl

theorem call_not_boolean : accepted "assert.sameValue(Array.prototype.findIndex.call(0,()=>{}),-1);assert.sameValue(Array.prototype.findLastIndex.call(true,()=>{}),-1);" Program.both = false :=
  by kernel_rfl

theorem unread : accepted "assert.sameValue(Array.prototype.find.call(true,()=>{}),undefined);assert.sameValue(Array.prototype.findLast.call(false,()=>{}),undefined);0;" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorBoolean
