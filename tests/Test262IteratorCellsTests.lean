import Test262IteratorCells
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.ArrayFrom.TextSource.open_iff
#print axioms JsProof.Objects.Iteration.ArrayFrom.TextSource.sound
#print axioms JsProof.Objects.Iteration.ArrayFrom.TextSource.Steps.complete
#print axioms JsProof.Objects.Iteration.ArrayFrom.TextSource.Steps.unique
#print axioms JsProof.Test262.IteratorCells.literal_ok
#print axioms JsProof.Test262.IteratorCells.buffer
#print axioms JsProof.Test262.IteratorCells.deleted
#print axioms JsProof.Test262.IteratorCells.array_step
#print axioms JsProof.Test262.IteratorCells.string_step
#print axioms JsProof.Test262.IteratorCells.unboxed
#print axioms JsProof.Test262.IteratorCells.array_created
#print axioms JsProof.Test262.IteratorCells.wrapped
#print axioms JsProof.Test262.IteratorCells.via_species
#print axioms JsProof.Test262.IteratorCells.mapped
#print axioms JsProof.Test262.IteratorCells.everyIndex_ok
#print axioms JsProof.Test262.IteratorCells.matched
#print axioms JsProof.Test262.IteratorCells.comparisons
#print axioms JsProof.Test262.IteratorCells.membership
#print axioms JsProof.Test262.IteratorCells.observations
#print axioms JsProof.Test262.IteratorCells.dense
#print axioms JsProof.Test262.IteratorCells.copied
#print axioms JsProof.Test262.IteratorCells.Copied.unique
#print axioms JsProof.Test262.IteratorCells.repeated
#print axioms JsProof.Test262.IteratorCells.finished
#print axioms JsProof.Test262.IteratorCells.run_iff
#print axioms JsProof.Test262.IteratorCells.Complete.unique
#print axioms JsProof.Test262.IteratorCells.accept_iff
#print axioms JsProof.Test262.IteratorCells.passBoth
#print axioms JsProof.Test262.IteratorCells.lexAll
#print axioms JsProof.Test262.IteratorCells.parse
#print axioms JsProof.Test262.IteratorCells.Program.both
#print axioms JsProof.Test262.IteratorCells.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem mapped_after_dense : accepted "const length=2;const newlyCreatedArray=Array.from({length});assert.sameValue(newlyCreatedArray.length,length);assert.compareArray(newlyCreatedArray,[undefined,undefined]);const newlyCreatedAndMappedArray=Array.from({length}).map(x=>-7);assert.sameValue(newlyCreatedAndMappedArray.length,length);assert.compareArray(newlyCreatedAndMappedArray,[-7,-7]);" Program.helpers = true :=
  by kernel_rfl

theorem source_holes : accepted "var array=[-0,,3,,];var result=Array.from(array);assert.sameValue(result.length,4);assert.sameValue(result[0],-0);assert.sameValue(result[1],undefined);assert.notSameValue(result,array);assert(result instanceof Array);" Program.both = true :=
  by kernel_rfl

theorem surrogates : accepted "var arrLikeSource='\\uD842\\uDFB7\\uD800';var result=Array.from(arrLikeSource);assert.sameValue(result.length,2);assert.sameValue(result[0],'\\uD842\\uDFB7');assert.sameValue(result[1],'\\uD800');" Program.both = true :=
  by kernel_rfl

theorem byte_length : accepted "var arrayBuffer=new ArrayBuffer(1);var result=Array.from(arrayBuffer);assert.sameValue(result.length,0);" Program.both = true :=
  by kernel_rfl

theorem automatic_semicolon : accepted "var obj={1:0}\nvar a=Array.from(obj);assert.sameValue(a.length,0);" Program.both = true :=
  by kernel_rfl

theorem executable_deletion : accepted "var array=[4,5];var expectedArray=[4,,];var obj={length:2,0:4,1:5};delete obj[1];var a=Array.from(obj);for(var j=0;j<expectedArray.length;j++){assert.sameValue(a[j],expectedArray[j]);}" Program.both = true :=
  by kernel_rfl

theorem numeric_wrapper : accepted "var array=[,4];var obj={length:2,1:4};var a=Array.from.call(Object,obj);assert.sameValue(typeof a,'object');for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" Program.both = true :=
  by kernel_rfl

theorem mapper_error : accepted "var array=[null];function mapFnThrows(value,index,obj){throw new Test262Error();}assert.throws(Test262Error,function(){Array.from(array,mapFnThrows);});" Program.both = true :=
  by kernel_rfl

theorem no_implicit_semicolon : accepted "var obj={1:0} var a=Array.from(obj);assert.sameValue(a.length,0);" Program.both = false :=
  by kernel_rfl

theorem wrong_zero : accepted "var array=[-0,,3,,];var result=Array.from(array);assert.sameValue(result.length,4);assert.sameValue(result[0],0);assert.sameValue(result[1],undefined);assert.notSameValue(result,array);assert(result instanceof Array);" Program.both = false :=
  by kernel_rfl

theorem split_pair : accepted "var arrLikeSource='\\uD842\\uDFB7\\uD800';var result=Array.from(arrLikeSource);assert.sameValue(result.length,3);assert.sameValue(result[0],'\\uD842\\uDFB7');assert.sameValue(result[1],'\\uD800');" Program.both = false :=
  by kernel_rfl

theorem mapper_unreached : accepted "var array=[];function mapFnThrows(value,index,obj){throw new Test262Error();}assert.throws(Test262Error,function(){Array.from(array,mapFnThrows);});" Program.both = false :=
  by kernel_rfl

theorem delete_other : accepted "var array=[4,5];var expectedArray=[4,,];var obj={length:2,0:4,1:5};delete obj[0];var a=Array.from(obj);for(var j=0;j<expectedArray.length;j++){assert.sameValue(a[j],expectedArray[j]);}" Program.both = false :=
  by kernel_rfl

theorem wrong_ordinal : accepted "var array=[,4];var obj={length:2,1:5};var a=Array.from.call(Object,obj);assert.sameValue(typeof a,'object');for(var j=0;j<a.length;j++){assert.sameValue(a[j],array[j]);}" Program.both = false :=
  by kernel_rfl

theorem arrow_asi : accepted "const length=2;const newlyCreatedArray=Array.from({length});assert.sameValue(newlyCreatedArray.length,length);assert.compareArray(newlyCreatedArray,[undefined,undefined]);const newlyCreatedAndMappedArray=Array.from({length}).map(x\n=>-7);assert.sameValue(newlyCreatedAndMappedArray.length,length);assert.compareArray(newlyCreatedAndMappedArray,[-7,-7]);" Program.helpers = false :=
  by kernel_rfl

theorem map_skipped : accepted "const length=2;const newlyCreatedArray=Array.from({length});assert.sameValue(newlyCreatedArray.length,length);assert.compareArray(newlyCreatedArray,[undefined,undefined]);const newlyCreatedAndMappedArray=Array.from({length}).map(x=>-7);assert.sameValue(newlyCreatedAndMappedArray.length,length);assert.compareArray(newlyCreatedAndMappedArray,[undefined,-7]);" Program.helpers = false :=
  by kernel_rfl

theorem helper_required : accepted "const length=2;const newlyCreatedArray=Array.from({length});assert.sameValue(newlyCreatedArray.length,length);assert.compareArray(newlyCreatedArray,[undefined,undefined]);const newlyCreatedAndMappedArray=Array.from({length}).map(x=>-7);assert.sameValue(newlyCreatedAndMappedArray.length,length);assert.compareArray(newlyCreatedAndMappedArray,[-7,-7]);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorCells
