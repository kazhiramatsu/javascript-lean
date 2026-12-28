import Test262ArraySparse
import Test262Reflexivity

/-!
Synthetic array traversals with distant indices, fresh identities,
argument counts, fold seeds, missing callbacks and malformed programs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArraySparse.lexAll
#print axioms JsProof.Test262.ArraySparse.parse
#print axioms JsProof.Test262.ArraySparse.verify
#print axioms JsProof.Test262.ArraySparse.constructed
#print axioms JsProof.Test262.ArraySparse.Produced.length
#print axioms JsProof.Test262.ArraySparse.Produced.preserves
#print axioms JsProof.Test262.ArraySparse.Produced.distinct
#print axioms JsProof.Test262.ArraySparse.grown
#print axioms JsProof.Test262.ArraySparse.prepared
#print axioms JsProof.Test262.ArraySparse.argument_count
#print axioms JsProof.Test262.ArraySparse.answer_iff
#print axioms JsProof.Test262.ArraySparse.read_before_compare
#print axioms JsProof.Test262.ArraySparse.examined
#print axioms JsProof.Test262.ArraySparse.last_position
#print axioms JsProof.Test262.ArraySparse.right_neighbor
#print axioms JsProof.Test262.ArraySparse.first_position
#print axioms JsProof.Test262.ArraySparse.left_neighbor
#print axioms JsProof.Test262.ArraySparse.checked_pair
#print axioms JsProof.Test262.ArraySparse.neighbor_reads
#print axioms JsProof.Test262.ArraySparse.seed_reads
#print axioms JsProof.Test262.ArraySparse.ordinary_ops
#print axioms JsProof.Test262.ArraySparse.replay
#print axioms JsProof.Test262.ArraySparse.event_body
#print axioms JsProof.Test262.ArraySparse.species
#print axioms JsProof.Test262.ArraySparse.event_arity
#print axioms JsProof.Test262.ArraySparse.complete
#print axioms JsProof.Test262.ArraySparse.unabridged
#print axioms JsProof.Test262.ArraySparse.observed_visits
#print axioms JsProof.Test262.ArraySparse.sound
#print axioms JsProof.Test262.ArraySparse.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem largeIndex : sample "function callbackfn(val,Idx,obj){if(arguments.length===3)//inspect\nreturn true;} var arr=[3,new Object()];arr[1000001]=-1.2; assert.sameValue(arr.every(callbackfn),true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.largeIndex

theorem someCase : sample "function callbackfn(val,idx,obj){if(arguments.length===3)//inspect\nreturn false;else return true;} var arr=[3,new Object()];arr[1000001]=-1.2; assert.sameValue(arr.some(callbackfn),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.someCase

theorem invalidCount : sample "function callbackfn(val,Idx,obj){if(arguments.length===4)//inspect\nreturn true;} var arr=[3,new Object()];arr[1000001]=-1.2; assert.sameValue(arr.every(callbackfn),true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.invalidCount

theorem splitArity : sample "function callbackfn(val,Idx,obj){if(arguments.length===3)//inspect\nreturn\ntrue;} var arr=[3,new Object()];arr[1000001]=-1.2; assert.sameValue(arr.every(callbackfn),true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.splitArity

theorem invalidIndex : sample "function callbackfn(val,Idx,obj){if(arguments.length===3)//inspect\nreturn true;} var arr=[3,new Object()];arr[4294967295]=-1.2; assert.sameValue(arr.every(callbackfn),true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.invalidIndex

theorem mapHandles : sample "var bPar=true; var bCalled=false; function callbackfn(val,idx,obj){bCalled=true; if(obj[idx]!==val)bPar=false;} var srcArr=[1,new Object(),new Object(),null,true,0];srcArr[1999999]=-8.7;var resArr=srcArr.map(callbackfn); assert.sameValue(bCalled,true);assert.sameValue(bPar,true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.mapHandles

theorem filterHandles : sample "var bPar=true; var bCalled=false; function callbackfn(val,idx,obj){bCalled=true; if(obj[idx]!==val)bPar=false;} var srcArr=[1,new Object(),new Object(),null,true,0];srcArr[1999999]=-8.7;var resArr=srcArr.filter(callbackfn); assert.sameValue(bCalled,true);assert.sameValue(bPar,true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.filterHandles

theorem selfNaN : sample "var bPar=true; var bCalled=false; function callbackfn(val,idx,obj){bCalled=true; if(obj[idx]!==val)bPar=false;} var srcArr=[NaN,new Object(),new Object(),null,true,0];srcArr[1999999]=-8.7;var resArr=srcArr.map(callbackfn); assert.sameValue(bCalled,true);assert.sameValue(bPar,false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.selfNaN

theorem wrongFlag : sample "var bPar=true; var bCalled=false; function callbackfn(val,idx,obj){bCalled=true; if(obj[idx]!==val)bPar=false;} var srcArr=[1,new Object(),new Object(),null,true,0];srcArr[1999999]=-8.7;var resArr=srcArr.map(callbackfn); assert.sameValue(bCalled,false);assert.sameValue(bPar,true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.wrongFlag

theorem eachHandle : sample "var bPar=true; var bCalled=false; function callbackfn(val,idx,obj){bCalled=true; if(obj[idx]!==val)bPar=false;} var arr=[1,new Object(),new Object(),null,true,0];arr[1999999]=-8.7;arr.forEach(callbackfn); assert.sameValue(bCalled,true);assert.sameValue(bPar,true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.eachHandle

theorem leftFold : sample "function callbackfn(prevVal,curVal,idx,obj){if(idx>0&&obj[idx]===curVal&&obj[idx-1]===prevVal)return curVal;else return false;} var arr=[1,new Object(),\"z\"];assert.sameValue(arr.reduce(callbackfn),\"z\");" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.leftFold

theorem seedRight : sample "var bParCorrect=true; var arr=[2,\"u\",new Object()];var initialValue=7.5;function callbackfn(prevVal,curVal,idx,obj){if(idx===obj.length-1&&obj[idx]===curVal&&prevVal===initialValue)return curVal;else if(idx+1<obj.length&&obj[idx]===curVal&&obj[idx+1]===prevVal)return curVal;else return false;}assert.sameValue(arr.reduceRight(callbackfn,initialValue),2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.seedRight

theorem seedLeft : sample "var bParCorrect=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===0&&obj[idx]===curVal&&prevVal===initialValue)return curVal;else if(idx>0&&obj[idx]===curVal&&obj[idx-1]===prevVal)return curVal;else return false;} var arr=[1,new Object(),\"z\"];var initialValue=4.3;assert.sameValue(arr.reduce(callbackfn,initialValue),\"z\");" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.seedLeft

theorem rightFold : sample "function callbackfn(prevVal,curVal,idx,obj){if(idx+1<obj.length&&obj[idx]===curVal&&obj[idx+1]===prevVal)return curVal;else return false;} var arr=[1,new Object(),\"z\"];assert.sameValue(arr.reduceRight(callbackfn),1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.rightFold

theorem badFold : sample "var bParCorrect=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===0&&obj[idx]===curVal&&prevVal===initialValue)return curVal;else if(idx>0&&obj[idx]===curVal&&obj[idx+1]===prevVal)return curVal;else return false;} var arr=[1,new Object(),\"z\"];var initialValue=4.3;assert.sameValue(arr.reduce(callbackfn,initialValue),\"z\");" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.badFold

theorem wrongSeed : sample "var bParCorrect=true; var arr=[2,\"u\",new Object()];var initialValue=7.5;function callbackfn(prevVal,curVal,idx,obj){if(idx===obj.length-1&&obj[idx]===curVal&&prevVal===prevVal)return curVal;else if(idx+1<obj.length&&obj[idx]===curVal&&obj[idx+1]===prevVal)return curVal;else return false;}assert.sameValue(arr.reduceRight(callbackfn,initialValue),2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.wrongSeed

theorem noSeed : sample "function callbackfn(prevVal,curVal,idx,obj){if(idx>0&&obj[idx]===curVal&&obj[idx-1]===prevVal)return curVal;else return false;} var arr=[];assert.sameValue(arr.reduce(callbackfn),\"z\");" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.noSeed

theorem noTail : sample "function callbackfn(prevVal,curVal,idx,obj){if(idx+1<obj.length&&obj[idx]===curVal&&obj[idx+1]===prevVal)return curVal;else return false;} var arr=[1,new Object(),\"z\"];assert.sameValue(arr.reduceRight(callbackfn),1);assert(false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySparse.noTail
end JsProof.Test262.ArraySparse
