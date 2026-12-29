import Test262TypedOwnKeys
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayIndex (Prepared)
open TypedArrays.Keys (plan Ordinary)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding family finish nat)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open ByteConversions (Column)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedOwnKeys.lexAll
#print axioms JsProof.Test262.TypedOwnKeys.parse
#print axioms JsProof.Test262.TypedOwnKeys.verify
#print axioms JsProof.Test262.TypedOwnKeys.started
#print axioms JsProof.Test262.TypedOwnKeys.effects
#print axioms JsProof.Test262.TypedOwnKeys.ordinary
#print axioms JsProof.Test262.TypedOwnKeys.native
#print axioms JsProof.Test262.TypedOwnKeys.produced
#print axioms JsProof.Test262.TypedOwnKeys.returned
#print axioms JsProof.Test262.TypedOwnKeys.verified
#print axioms JsProof.Test262.TypedOwnKeys.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem bare_keys : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2]));var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0']));var sample2=new TA(makeCtorArg(5)).subarray(3);var result2=Reflect.ownKeys(sample2);assert(compareArray(result2,['0','1']));var sample3=new TA(makeCtorArg(0));var result3=Reflect.ownKeys(sample3);assert(compareArray(result3,[]));var sample4=new TA();var result4=Reflect.ownKeys(sample4);assert(compareArray(result4,[]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.bare_keys

theorem named_keys : probeScript "TypedArray.prototype[3]=42;TypedArray.prototype.bar=42;testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2]));sample1.test262=42;sample1.ecma262=42;var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0','test262','ecma262']));var sample2=new TA(makeCtorArg(5)).subarray(3);sample2.test262=42;sample2.ecma262=42;var result2=Reflect.ownKeys(sample2);assert(compareArray(result2,['0','1','test262','ecma262']));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.named_keys

theorem symbol_keys : probeScript "var s1=Symbol('1'); var s2=Symbol('2');TypedArray.prototype[3]=42;TypedArray.prototype.bar=42;testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2n]));sample1[s1]=42;sample1[s2]=42;sample1.test262=42;sample1.ecma262=42;var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0','test262','ecma262',s1,s2]));var sample2=new TA(makeCtorArg(5)).subarray(3);sample2[s1]=42;sample2[s2]=42;sample2.test262=42;sample2.ecma262=42;var result2=Reflect.ownKeys(sample2);assert(compareArray(result2,['0','1','test262','ecma262',s1,s2]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.symbol_keys

theorem hidden_keys : probeScript "var s=Symbol('1');testWithTypedArrayConstructors(function(TA){var sample=new TA();Object.defineProperty(sample,s,{value:42,enumerable:false});Object.defineProperty(sample,'test262',{value:42,enumerable:false});var result=Reflect.ownKeys(sample);assert(compareArray(result,['test262',s]),'probe');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.hidden_keys

theorem reject_parent_index : probeScript "TypedArray.prototype[3]=42;TypedArray.prototype.bar=42;testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2]));sample1.test262=42;sample1.ecma262=42;var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0','3','test262','ecma262']));var sample2=new TA(makeCtorArg(5)).subarray(3);sample2.test262=42;sample2.ecma262=42;var result2=Reflect.ownKeys(sample2);assert(compareArray(result2,['0','1','test262','ecma262']));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.reject_parent_index

theorem reject_symbol_first : probeScript "var s1=Symbol('1'); var s2=Symbol('2');TypedArray.prototype[3]=42;TypedArray.prototype.bar=42;testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2n]));sample1[s1]=42;sample1[s2]=42;sample1.test262=42;sample1.ecma262=42;var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0',s1,s2,'test262','ecma262']));var sample2=new TA(makeCtorArg(5)).subarray(3);sample2[s1]=42;sample2[s2]=42;sample2.test262=42;sample2.ecma262=42;var result2=Reflect.ownKeys(sample2);assert(compareArray(result2,['0','1','test262','ecma262',s1,s2]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.reject_symbol_first

theorem reject_wrong_view : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2]));var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0']));var sample2=new TA(makeCtorArg(5)).subarray(3);var result2=Reflect.ownKeys(sample1);assert(compareArray(result2,['0','1']));var sample3=new TA(makeCtorArg(0));var result3=Reflect.ownKeys(sample3);assert(compareArray(result3,[]));var sample4=new TA();var result4=Reflect.ownKeys(sample4);assert(compareArray(result4,[]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.reject_wrong_view

theorem reject_missing_key : probeScript "var s=Symbol('1');testWithTypedArrayConstructors(function(TA){var sample=new TA();Object.defineProperty(sample,s,{value:42,enumerable:false});Object.defineProperty(sample,'test262',{value:42,enumerable:false});var result=Reflect.ownKeys(sample);assert(compareArray(result,['test262']),'probe');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.reject_missing_key

theorem reject_unknown_symbol : probeScript "TypedArray.prototype[3]=42;TypedArray.prototype.bar=42;testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([2]));sample1.test262=42;sample1.ecma262=42;var result1=Reflect.ownKeys(sample1);assert(compareArray(result1,['0','test262','ecma262',s1]));var sample2=new TA(makeCtorArg(5)).subarray(3);sample2.test262=42;sample2.ecma262=42;var result2=Reflect.ownKeys(sample2);assert(compareArray(result2,['0','1','test262','ecma262']));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnKeys.reject_unknown_symbol
#print axioms JsProof.Objects.TypedArrays.Keys.Plan.project
#print axioms JsProof.Objects.TypedArrays.Keys.enumerate
#print axioms JsProof.Objects.TypedArrays.Keys.detached
#print axioms JsProof.Objects.TypedArrays.Keys.distinct
#print axioms JsProof.Objects.TypedArrays.Keys.installed
#print axioms JsProof.Objects.TypedArrays.Keys.created

-- The abstract key list need not fit a returned JS Array, and the proof
-- computes a distant index without expanding any preceding keys.
def large : Witness := ⟨0,⟨.uint8,1,0,none⟩,.live 4294967295⟩

theorem frontier :
    TypedArrays.Keys.position (plan large (subject .words)).expand 4294967294 =
      some (key "4294967294") := by
  rw [TypedArrays.Keys.Plan.project]
  kernel_rfl

theorem ordinary_tail :
    TypedArrays.Keys.position (plan large (subject .words)).expand 4294967295 =
      some (key "test262") := by
  rw [TypedArrays.Keys.Plan.project]
  kernel_rfl

#print axioms JsProof.Test262.TypedOwnKeys.frontier
#print axioms JsProof.Test262.TypedOwnKeys.ordinary_tail
end JsProof.Test262.TypedOwnKeys
