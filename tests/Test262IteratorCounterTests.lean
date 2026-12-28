import Test262IteratorCounter
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorCounter.prepared
#print axioms JsProof.Test262.IteratorCounter.consumed
#print axioms JsProof.Test262.IteratorCounter.pushed
#print axioms JsProof.Test262.IteratorCounter.logged
#print axioms JsProof.Test262.IteratorCounter.observed
#print axioms JsProof.Test262.IteratorCounter.visited
#print axioms JsProof.Test262.IteratorCounter.filtered
#print axioms JsProof.Test262.IteratorCounter.distinct_symbol
#print axioms JsProof.Test262.IteratorCounter.symbols_unique
#print axioms JsProof.Test262.IteratorCounter.element_count
#print axioms JsProof.Test262.IteratorCounter.accessed
#print axioms JsProof.Test262.IteratorCounter.callback_checked
#print axioms JsProof.Test262.IteratorCounter.delivered
#print axioms JsProof.Test262.IteratorCounter.folded
#print axioms JsProof.Test262.IteratorCounter.verified
#print axioms JsProof.Test262.IteratorCounter.run_iff
#print axioms JsProof.Test262.IteratorCounter.Complete.unique
#print axioms JsProof.Test262.IteratorCounter.accept_iff
#print axioms JsProof.Test262.IteratorCounter.passBoth
#print axioms JsProof.Test262.IteratorCounter.lexAll
#print axioms JsProof.Test262.IteratorCounter.parse
#print axioms JsProof.Test262.IteratorCounter.Program.both
#print axioms JsProof.Test262.IteratorCounter.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem filteredCount : accepted "function* g(){yield -0;yield 2;yield 3;}let iterator=g();let predicateCalls=4;iterator=iterator.filter(value=>{++predicateCalls;return value!==0;});let resultCount=1;for(let value of iterator){++resultCount;assert.sameValue(value,resultCount);}assert.sameValue(resultCount,3);let {value,done}=iterator.next();assert.sameValue(value,undefined);assert.sameValue(done,true);" Program.both = true :=
  by kernel_rfl

theorem missed : accepted "function* g(){yield -0;yield 2;yield 4;}let iterator=g();let predicateCalls=4;iterator=iterator.filter(value=>{++predicateCalls;return value!==0;});let resultCount=1;for(let value of iterator){++resultCount;assert.sameValue(value,resultCount);}assert.sameValue(resultCount,3);let {value,done}=iterator.next();assert.sameValue(value,undefined);assert.sameValue(done,true);" Program.both = false :=
  by kernel_rfl

theorem pushedBoth : accepted "let effects=[];function* g(){yield -0;yield NaN;}g().forEach((value,count)=>{effects.push(value,count);});assert.compareArray(effects,[-0,0,NaN,1]);" Program.helpers = true :=
  by kernel_rfl

theorem zeroSign : accepted "let effects=[];function* g(){yield -0;yield NaN;}g().forEach((value,count)=>{effects.push(value,count);});assert.compareArray(effects,[0,0,NaN,1]);" Program.helpers = false :=
  by kernel_rfl

theorem mixed : accepted "const values=[NaN,-0,Symbol(),{},undefined,()=>{}];let iter=values[Symbol.iterator]();let assertionCount=0;let initialValue={};let result=iter.reduce((memo,v,count)=>{if(count==0){assert.sameValue(memo,initialValue);}else{assert.sameValue(memo,values[count-1]);}++assertionCount;return v;},initialValue);assert.sameValue(result,values[values.length-1]);assert.sameValue(assertionCount,values.length);" Program.both = true :=
  by kernel_rfl

theorem empty : accepted "const values=[];let iter=values[Symbol.iterator]();let assertionCount=0;let initialValue={};let result=iter.reduce((memo,v,count)=>{if(count==0){assert.sameValue(memo,initialValue);}else{assert.sameValue(memo,values[count-1]);}++assertionCount;return v;},initialValue);assert.sameValue(result,values[values.length-1]);assert.sameValue(assertionCount,values.length);" Program.both = false :=
  by kernel_rfl

theorem wrongCount : accepted "const values=[[]];let iter=values[Symbol.iterator]();let assertionCount=2;let initialValue={};let result=iter.reduce((memo,v,count)=>{if(count==0){assert.sameValue(memo,initialValue);}else{assert.sameValue(memo,values[count-1]);}++assertionCount;return v;},initialValue);assert.sameValue(result,values[values.length-1]);assert.sameValue(assertionCount,values.length);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorCounter
