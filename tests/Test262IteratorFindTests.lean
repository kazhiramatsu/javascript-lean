import Test262IteratorFind
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

def acceptedInMode (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem sloppy_mode :
    let src := "var result;[6].findIndex(function(kValue,k,O){result=this;});assert.sameValue(result,this);var o={};[7].findLast(function(){result=this;},o);assert.sameValue(result,o);"
    acceptedInMode src (fun p => p.check false) = true ∧
    acceptedInMode src (fun p => p.check true) = false := by
  constructor <;> kernel_rfl

theorem strict_mode :
    let src := "var result;[6].findIndex(function(kValue,k,O){result=this;});assert.sameValue(result,undefined);var o={};[7].findLast(function(){result=this;},o);assert.sameValue(result,o);"
    acceptedInMode src (fun p => p.check true) = true ∧
    acceptedInMode src (fun p => p.check false) = false := by
  constructor <;> kernel_rfl
#print axioms JsProof.Test262.IteratorFind.source_bound
#print axioms JsProof.Test262.IteratorFind.removed
#print axioms JsProof.Test262.IteratorFind.grown
#print axioms JsProof.Test262.IteratorFind.edited
#print axioms JsProof.Test262.IteratorFind.method
#print axioms JsProof.Test262.IteratorFind.direct_read
#print axioms JsProof.Test262.IteratorFind.arguments
#print axioms JsProof.Test262.IteratorFind.logged
#print axioms JsProof.Test262.IteratorFind.nocallable
#print axioms JsProof.Test262.IteratorFind.fails_length
#print axioms JsProof.Test262.IteratorFind.highest
#print axioms JsProof.Test262.IteratorFind.receiver
#print axioms JsProof.Test262.IteratorFind.Report.correct
#print axioms JsProof.Test262.IteratorFind.case_iff
#print axioms JsProof.Test262.IteratorFind.Checked.unique
#print axioms JsProof.Test262.IteratorFind.Checked.agrees
#print axioms JsProof.Test262.IteratorFind.check_iff
#print axioms JsProof.Test262.IteratorFind.both_iff
#print axioms JsProof.Test262.IteratorFind.pass
#print axioms JsProof.Test262.IteratorFind.passBoth
#print axioms JsProof.Test262.IteratorFind.lexAll
#print axioms JsProof.Test262.IteratorFind.parse
#print axioms JsProof.Test262.IteratorFind.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem ascending_edit : accepted "var arr=[2,3,4];var results=[];arr.find(function(kValue){if(results.length===0){arr.splice(1,1);}results.push(kValue);});assert.sameValue(results.length,3);assert.sameValue(results[1],4);assert.sameValue(results[2],undefined);results=[];arr=[6,7];arr.find(function(kValue){if(results.length===0){arr.push(2);arr[1]=8;}results.push(kValue);});assert.sameValue(results.length,2);assert.sameValue(results[1],8);" = true :=
  by kernel_rfl

theorem descending_edit : accepted "var arr=[2,3,4];var results=[];arr.findLastIndex(function(kValue){if(results.length===0){arr.splice(1,1);}results.push(kValue);});assert.sameValue(results.length,3);assert.sameValue(results[1],4);assert.sameValue(results[2],2);results=[];arr=[6,7];arr.findLastIndex(function(kValue){if(results.length===0){arr.push(2);arr[0]=8;}results.push(kValue);});assert.sameValue(results.length,2);assert.sameValue(results[1],8);" = true :=
  by kernel_rfl

theorem report_hole : accepted "var arr=[3,,1];var results=[];arr.findLast(function(){results.push(arguments);});assert.sameValue(results.length,3);var result=results[0];assert.sameValue(result[0],1);assert.sameValue(result[1],2);assert.sameValue(result[2],arr);assert.sameValue(result.length,3);result=results[1];assert.sameValue(result[0],undefined);assert.sameValue(result[1],1);assert.sameValue(result[2],arr);assert.sameValue(result.length,3);result=results[2];assert.sameValue(result[0],3);assert.sameValue(result[1],0);assert.sameValue(result[2],arr);assert.sameValue(result.length,3);" = true :=
  by kernel_rfl

theorem invalid_values : accepted "assert.throws(TypeError,function(){[].findIndex([]);});assert.throws(TypeError,function(){[].findIndex(/./);});assert.throws(TypeError,function(){[].findIndex({});});assert.throws(TypeError,function(){[].findIndex(-1);});assert.throws(TypeError,function(){[].findIndex(null);});assert.throws(TypeError,function(){[].findIndex(undefined);});" = true :=
  by kernel_rfl

theorem symbol_stops : accepted "var o={};o.length=Symbol(42);assert.throws(TypeError,function(){[].find.call(o,function(){});});" = true :=
  by kernel_rfl

theorem no_calls : accepted "var called=false;var predicate=function(){called=true;return true;};var result=[].findLastIndex(predicate);assert.sameValue(called,false);assert.sameValue(result,-1);" = true :=
  by kernel_rfl

theorem call_on_hole : accepted "var predicate=function(){throw new Test262Error();};assert.throws(Test262Error,function(){[,].findLast(predicate);});" = true :=
  by kernel_rfl

theorem one_call_at_limit : accepted "var tooBigLength=9007199254740991;var maxExpectedIndex=9007199254740990;var arrayLike={length:tooBigLength};var calledWithIndex=[];Array.prototype.findLast.call(arrayLike,function(_value,index){calledWithIndex.push(index);return true;});assert.sameValue(calledWithIndex.length,1);assert.sameValue(calledWithIndex[0],maxExpectedIndex);" = true :=
  by kernel_rfl

theorem wrong_direction : accepted "var arr=[2,3,4];var results=[];arr.findLast(function(kValue){if(results.length===0){arr.splice(1,1);}results.push(kValue);});assert.sameValue(results.length,3);assert.sameValue(results[1],4);assert.sameValue(results[2],undefined);results=[];arr=[6,7];arr.findLast(function(kValue){if(results.length===0){arr.push(2);arr[1]=8;}results.push(kValue);});assert.sameValue(results.length,2);assert.sameValue(results[1],8);" = false :=
  by kernel_rfl

theorem no_elision_skip : accepted "var arr=[3,,1];var results=[];arr.findLast(function(){results.push(arguments);});assert.sameValue(results.length,3);var result=results[0];assert.sameValue(result[0],1);assert.sameValue(result[1],2);assert.sameValue(result[2],arr);assert.sameValue(result.length,3);result=results[1];assert.sameValue(result[0],1);assert.sameValue(result[1],1);assert.sameValue(result[2],arr);assert.sameValue(result.length,3);result=results[2];assert.sameValue(result[0],3);assert.sameValue(result[1],0);assert.sameValue(result[2],arr);assert.sameValue(result.length,3);" = false :=
  by kernel_rfl

theorem nonglobal : accepted "assert.throws(TypeError,function(){[].findIndex([]);});assert.throws(TypeError,function(){[].findIndex(/ ./);});assert.throws(TypeError,function(){[].findIndex({});});assert.throws(TypeError,function(){[].findIndex(-1);});assert.throws(TypeError,function(){[].findIndex(null);});assert.throws(TypeError,function(){[].findIndex(undefined);});" = false :=
  by kernel_rfl

theorem wrong_result : accepted "var called=false;var predicate=function(){called=true;return true;};var result=[].findLastIndex(predicate);assert.sameValue(called,false);assert.sameValue(result,0);" = false :=
  by kernel_rfl

theorem throw_unreachable : accepted "var predicate=function(){throw new Test262Error();};assert.throws(Test262Error,function(){[].findLast(predicate);});" = false :=
  by kernel_rfl

theorem wrong_index : accepted "var tooBigLength=9007199254740991;var maxExpectedIndex=9007199254740991;var arrayLike={length:tooBigLength};var calledWithIndex=[];Array.prototype.findLast.call(arrayLike,function(_value,index){calledWithIndex.push(index);return true;});assert.sameValue(calledWithIndex.length,1);assert.sameValue(calledWithIndex[0],maxExpectedIndex);" = false :=
  by kernel_rfl

theorem wrong_mode : accepted "var result;[6].findIndex(function(kValue,k,O){result=this;});assert.sameValue(result,this);var o={};[7].findLast(function(){result=this;},o);assert.sameValue(result,o);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorFind
