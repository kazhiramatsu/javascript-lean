import Test262AsyncIteratorConstruct
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.AsyncIteratorConstruct.verify
#print axioms JsProof.Test262.AsyncIteratorConstruct.actual_arguments
#print axioms JsProof.Test262.AsyncIteratorConstruct.argument_counts
#print axioms JsProof.Test262.AsyncIteratorConstruct.preserves_length
#print axioms JsProof.Test262.AsyncIteratorConstruct.configurable
#print axioms JsProof.Test262.AsyncIteratorConstruct.replaced
#print axioms JsProof.Test262.AsyncIteratorConstruct.denied
#print axioms JsProof.Test262.AsyncIteratorConstruct.readonly_length
#print axioms JsProof.Test262.AsyncIteratorConstruct.thrown_setter
#print axioms JsProof.Test262.AsyncIteratorConstruct.setter_length
#print axioms JsProof.Test262.AsyncIteratorConstruct.live_return
#print axioms JsProof.Test262.AsyncIteratorConstruct.after_acquisition
#print axioms JsProof.Test262.AsyncIteratorConstruct.yields
#print axioms JsProof.Test262.AsyncIteratorConstruct.bumped
#print axioms JsProof.Test262.AsyncIteratorConstruct.no_close_after_done
#print axioms JsProof.Test262.AsyncIteratorConstruct.normal_length
#print axioms JsProof.Test262.AsyncIteratorConstruct.denied_length
#print axioms JsProof.Test262.AsyncIteratorConstruct.in_order
#print axioms JsProof.Test262.AsyncIteratorConstruct.closes_on_failure
#print axioms JsProof.Test262.AsyncIteratorConstruct.async_done
#print axioms JsProof.Test262.AsyncIteratorConstruct.sync_done
#print axioms JsProof.Test262.AsyncIteratorConstruct.same_frame
#print axioms JsProof.Test262.AsyncIteratorConstruct.unchanged
#print axioms JsProof.Test262.AsyncIteratorConstruct.observed
#print axioms JsProof.Test262.AsyncIteratorConstruct.actual_get
#print axioms JsProof.Test262.AsyncIteratorConstruct.belongs
#print axioms JsProof.Test262.AsyncIteratorConstruct.all_claims
#print axioms JsProof.Test262.AsyncIteratorConstruct.preserved_failure
#print axioms JsProof.Test262.AsyncIteratorConstruct.length_not_closed
#print axioms JsProof.Test262.AsyncIteratorConstruct.run_iff
#print axioms JsProof.Test262.AsyncIteratorConstruct.completion
#print axioms JsProof.Test262.AsyncIteratorConstruct.check_iff
#print axioms JsProof.Test262.AsyncIteratorConstruct.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorConstruct.passBoth
#print axioms JsProof.Test262.AsyncIteratorConstruct.lexAll
#print axioms JsProof.Test262.AsyncIteratorConstruct.parse
#print axioms JsProof.Test262.AsyncIteratorConstruct.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem setterThrows : accepted "asyncTest(async()=>{class MyArray{set length(v){throw new Test262Error(\"length\");}}await assert.throwsAsync(Test262Error,()=>Array.fromAsync.call(MyArray,[7]));await assert.throwsAsync(Test262Error,()=>Array.fromAsync.call(MyArray,{length:0,}));});" = true :=
  by kernel_rfl

theorem values : accepted "asyncTest(async()=>{const constructorCalls=[];function MyArray(...args){constructorCalls.push(args);}let result=await Array.fromAsync.call(MyArray,[8]);assert(result instanceof MyArray);assert.sameValue(result[0],8);assert.compareArray(constructorCalls[0],[]);constructorCalls.splice(0);result=await Array.fromAsync.call(MyArray,{length:1,0:7});assert.sameValue(constructorCalls.length,1);assert.compareArray(constructorCalls[0],[1]);});" = true :=
  by kernel_rfl

theorem writable : accepted "asyncTest(async()=>{function MyArray(){Object.defineProperty(this,0,{enumerable:true,writable:true,configurable:false,value:5});}await assert.throwsAsync(TypeError,()=>Array.fromAsync.call(MyArray,[5]));});" = true :=
  by kernel_rfl

theorem readonly : accepted "asyncTest(async()=>{function MyArray(){Object.defineProperty(this,\"length\",{enumerable:true,writable:false,configurable:true,value:1});}await assert.throwsAsync(TypeError,()=>Array.fromAsync.call(MyArray,{length:1,0:5}));});" = true :=
  by kernel_rfl

theorem slots : accepted "asyncTest(async()=>{function MyArray(){this.length=2;for(let ix=0;ix<this.length;ix++){Object.defineProperty(this,ix,{enumerable:true,writable:false,configurable:true,value:5});}}let result=await Array.fromAsync.call(MyArray,[7]);assert.sameValue(result[0],7);assert.sameValue(result[1],5);assert.sameValue(result.length,1);});" = true :=
  by kernel_rfl

theorem plain : accepted "asyncTest(async()=>{const thisValue={length:35,0:9};let result=await Array.fromAsync.call(thisValue,[7]);assert(Array.isArray(result));assert.compareArray(result,[7]);});" = true :=
  by kernel_rfl

theorem builtinArray : accepted "asyncTest(async()=>{const promise=Array.fromAsync([3]);const array=await promise;assert(Array.isArray(array));});" = true :=
  by kernel_rfl

theorem asyncEnd : accepted "let returnCalled=false;const iterator={i:0,next(){return Promise.resolve(this.i<1?{value:this.i++,done:false}:{value:undefined,done:true});},return(){returnCalled=true;return Promise.resolve({done:true});},[Symbol.asyncIterator](){return this;}};asyncTest(async function(){const result=await Array.fromAsync(iterator);assert.compareArray(result,[0]);assert.sameValue(returnCalled,false);});" = true :=
  by kernel_rfl

theorem syncEnd : accepted "let returnCalled=false;const iterator={i:0,next(){return this.i<1?{value:this.i++,done:false}:{value:undefined,done:true};},return(){returnCalled=true;return {done:true};},[Symbol.iterator](){return this;}};asyncTest(async function(){const result=await Array.fromAsync(iterator);assert.compareArray(result,[0]);assert.sameValue(returnCalled,false);});" = true :=
  by kernel_rfl

theorem differentType : accepted "asyncTest(async()=>{class MyArray{set length(v){throw new Test262Error(\"length\");}}await assert.throwsAsync(TypeError,()=>Array.fromAsync.call(MyArray,[7]));await assert.throwsAsync(Test262Error,()=>Array.fromAsync.call(MyArray,{length:0,}));});" = false :=
  by kernel_rfl

theorem uncleared : accepted "asyncTest(async()=>{const constructorCalls=[];function MyArray(...args){constructorCalls.push(args);}let result=await Array.fromAsync.call(MyArray,[8]);assert(result instanceof MyArray);assert.sameValue(result[0],8);assert.compareArray(constructorCalls[0],[]);result=await Array.fromAsync.call(MyArray,{length:1,0:7});assert.sameValue(constructorCalls.length,1);assert.compareArray(constructorCalls[0],[1]);});" = false :=
  by kernel_rfl

theorem wrongArguments : accepted "asyncTest(async()=>{const constructorCalls=[];function MyArray(...args){constructorCalls.push(args);}let result=await Array.fromAsync.call(MyArray,[8]);assert(result instanceof MyArray);assert.sameValue(result[0],8);assert.compareArray(constructorCalls[0],[0]);constructorCalls.splice(0);result=await Array.fromAsync.call(MyArray,{length:1,0:7});assert.sameValue(constructorCalls.length,1);assert.compareArray(constructorCalls[0],[1]);});" = false :=
  by kernel_rfl

theorem descriptorMutation : accepted "asyncTest(async()=>{function MyArray(){Object.defineProperty(this,0,{enumerable:true,writable:true,configurable:true,value:5});}await assert.throwsAsync(TypeError,()=>Array.fromAsync.call(MyArray,[5]));});" = false :=
  by kernel_rfl

theorem wrongSeed : accepted "asyncTest(async()=>{function MyArray(){this.length=2;for(let ix=0;ix<this.length;ix++){Object.defineProperty(this,ix,{enumerable:true,writable:false,configurable:true,value:5});}}let result=await Array.fromAsync.call(MyArray,[7]);assert.sameValue(result[0],7);assert.sameValue(result[1],0);assert.sameValue(result.length,1);});" = false :=
  by kernel_rfl

theorem closedTwice : accepted "let returnCalled=false;const iterator={i:0,next(){return Promise.resolve(this.i<1?{value:this.i++,done:false}:{value:undefined,done:true});},return(){returnCalled=true;return Promise.resolve({done:true});},[Symbol.asyncIterator](){return this;}};asyncTest(async function(){const result=await Array.fromAsync(iterator);assert.compareArray(result,[0]);assert.sameValue(returnCalled,true);});" = false :=
  by kernel_rfl

theorem asiBreak : accepted "let returnCalled=false;const iterator={i:0,next(){return this.i<1?{value:this.i\n++,done:false}:{value:undefined,done:true};},return(){returnCalled=true;return {done:true};},[Symbol.iterator](){return this;}};asyncTest(async function(){const result=await Array.fromAsync(iterator);assert.compareArray(result,[0]);assert.sameValue(returnCalled,false);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorConstruct
