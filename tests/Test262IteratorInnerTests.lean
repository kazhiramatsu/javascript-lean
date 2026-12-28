import Test262IteratorInner
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorInner
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorInner.remembered
#print axioms JsProof.Test262.IteratorInner.dispatch_first
#print axioms JsProof.Test262.IteratorInner.dispatch_rest
#print axioms JsProof.Test262.IteratorInner.ValuesPath.advanced
#print axioms JsProof.Test262.IteratorInner.ValuesPath.exhausted
#print axioms JsProof.Test262.IteratorInner.filled
#print axioms JsProof.Test262.IteratorInner.pushed
#print axioms JsProof.Test262.IteratorInner.captured
#print axioms JsProof.Test262.IteratorInner.advanced
#print axioms JsProof.Test262.IteratorInner.applied
#print axioms JsProof.Test262.IteratorInner.started
#print axioms JsProof.Test262.IteratorInner.counts
#print axioms JsProof.Test262.IteratorInner.yields_once
#print axioms JsProof.Test262.IteratorInner.preserved
#print axioms JsProof.Test262.IteratorInner.fresh_delegate
#print axioms JsProof.Test262.IteratorInner.fallback_abrupt
#print axioms JsProof.Test262.IteratorInner.run_iff
#print axioms JsProof.Test262.IteratorInner.check_iff
#print axioms JsProof.Test262.IteratorInner.Passed.unique
#print axioms JsProof.Test262.IteratorInner.passBoth
#print axioms JsProof.Test262.IteratorInner.lexAll
#print axioms JsProof.Test262.IteratorInner.parse
#print axioms JsProof.Test262.IteratorInner.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem pushEach : accepted "function* g(){yield 1;yield 3;}let iter=g().flatMap((v,count)=>{let result=[];for(let i=1;i<v;++i){result.push(v);}return result;});assert.compareArray(Array.from(iter),[3,3]);" = true :=
  by kernel_rfl

theorem methodCounter : accepted "function* g(){yield 1;yield 3;}let iter=g().flatMap((v,count)=>{let i=1;return {next:function(){if(i<v){++i;return {value:v,done:false,};}else{return {value:undefined,done:true,};}},};});assert.compareArray(Array.from(iter),[3,3]);" = true :=
  by kernel_rfl

theorem levelOnce : accepted "let arr=[{next:function(){throw new Test262Error();},},];function* g(){yield arr;}let iter=g().flatMap(v=>v);assert.compareArray(Array.from(iter),arr);" = true :=
  by kernel_rfl

theorem distinctClosures : accepted "function* g(){yield 1;yield 2;}function* h(){yield \"q\";}let iter=g().flatMap(v=>{let n=h();return {[Symbol.iterator]:true,next:()=>n.next(),};});assert.throws(TypeError,function(){iter.next();});iter=g().flatMap(v=>{let n=h();return {[Symbol.iterator]:null,next:()=>n.next(),};});assert.compareArray(Array.from(iter),['q','q']);" = true :=
  by kernel_rfl

theorem wrongArray : accepted "function* g(){yield 1;yield 3;}let iter=g().flatMap((v,count)=>{let result=[];for(let i=1;i<v;++i){result.push(v);}return result;});assert.compareArray(Array.from(iter),[3]);" = false :=
  by kernel_rfl

theorem wrongMethod : accepted "function* g(){yield 1;yield 3;}let iter=g().flatMap((v,count)=>{let i=1;return {next:function(){if(i<v){++i;return {value:v,done:false,};}else{return {value:undefined,done:true,};}},};});assert.compareArray(Array.from(iter),[1,3,3]);" = false :=
  by kernel_rfl

theorem reusing : accepted "function* g(){yield 1;yield 2;}function* h(){yield \"q\";}let iter=g().flatMap(v=>{let n=h();return {[Symbol.iterator]:true,next:()=>n.next(),};});assert.throws(TypeError,function(){iter.next();});iter=g().flatMap(v=>{let n=h();return {[Symbol.iterator]:null,next:()=>n.next(),};});assert.compareArray(Array.from(iter),['q' ]);" = false :=
  by kernel_rfl

theorem notAMethod : accepted "function* g(){yield 1;yield 2;}function* h(){yield \"q\";}let iter=g().flatMap(v=>{let n=h();return {[Symbol.iterator]:true,next:()=>n.next(),};});assert.throws(TypeError,function(){iter.next();});iter=g().flatMap(v=>{let n=h();return {[Symbol.iterator]:false,next:()=>n.next(),};});assert.compareArray(Array.from(iter),['q','q']);" = false :=
  by kernel_rfl

theorem incompleteMember : accepted "let arr=[{next,];function* g(){yield arr;}let iter=g().flatMap(v=>v);assert.compareArray(Array.from(iter),arr);" = false :=
  by kernel_rfl

theorem symbolLevel : accepted "let arr=[{[Symbol.iterator]:function(){throw new Test262Error();},},];function* g(){yield arr;}let iter=g().flatMap(v=>v);assert.compareArray(Array.from(iter),arr);" = true :=
  by kernel_rfl

theorem splitYield : accepted "let arr=[{next:function(){throw new Test262Error();},},];function* g(){yield\r\narr;}let iter=g().flatMap(v=>v);assert.compareArray(Array.from(iter),arr);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorInner
