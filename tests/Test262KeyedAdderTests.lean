import Test262KeyedAdder
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.KeyedAdder.lexAll
#print axioms JsProof.Test262.KeyedAdder.parse
#print axioms JsProof.Test262.KeyedAdder.Program.both
#print axioms JsProof.Test262.KeyedAdder.Program.helpers
#print axioms JsProof.Test262.KeyedAdder.verified_iff
#print axioms JsProof.Test262.KeyedAdder.wrap_captured
#print axioms JsProof.Test262.KeyedAdder.iteratorMethod
#print axioms JsProof.Test262.KeyedAdder.noReturn
#print axioms JsProof.Test262.KeyedAdder.read_sound
#print axioms JsProof.Test262.KeyedAdder.done
#print axioms JsProof.Test262.KeyedAdder.item
#print axioms JsProof.Test262.KeyedAdder.resumed
#print axioms JsProof.Test262.KeyedAdder.inserted
#print axioms JsProof.Test262.KeyedAdder.finish_state
#print axioms JsProof.Test262.KeyedAdder.recorded
#print axioms JsProof.Test262.KeyedAdder.pairs
#print axioms JsProof.Test262.KeyedAdder.badWeak
#print axioms JsProof.Test262.KeyedAdder.construct_sound
#print axioms JsProof.Test262.KeyedAdder.no_poison
#print axioms JsProof.Test262.KeyedAdder.matched
#print axioms JsProof.Test262.KeyedAdder.normal
#print axioms JsProof.Test262.KeyedAdder.no_iterator
#print axioms JsProof.Test262.KeyedAdder.same_sound
#print axioms JsProof.Test262.KeyedAdder.pair_sound
#print axioms JsProof.Test262.KeyedAdder.list_sound
#print axioms JsProof.Test262.KeyedAdder.step_sound
#print axioms JsProof.Test262.KeyedAdder.steps_sound
#print axioms JsProof.Test262.KeyedAdder.accept_sound
#print axioms JsProof.Test262.KeyedAdder.separate
#print axioms JsProof.Test262.KeyedAdder.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def phases (source : String) : Option (List (Keyed.Constructor.Origin × Nat × Nat × Nat)) := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  let z ← p.run
  return z.history.reverse.map fun r => (r.phase,r.pulls,r.yielding,r.attempted)

theorem nullSkipPhases : phases "Map.prototype.set=null;var m=new Map(null);assert.sameValue(m.size,0);assert.throws(TypeError,function(){new Map([]);},'error');" =
    some [(.complete,0,0,0),(.notCallable,0,0,0)] := by kernel_rfl

theorem getterBeforeIteratorPhases : phases "Object.defineProperty(Map.prototype,'set',{get:function(){throw new Test262Error();}});new Map(undefined);new Map(null);assert.throws(Test262Error,function(){new Map([]);},'error');" =
    some [(.complete,0,0,0),(.complete,0,0,0),(.adderGet,0,0,0)] := by kernel_rfl

theorem invalidPairPhases : phases "assert.throws(TypeError,function(){new Map([[3,4],8]);},'error');" =
    some [(.notPair,2,2,1)] := by kernel_rfl

theorem weakPrimitiveEntryPhases : phases "assert.throws(TypeError,function(){new WeakMap([Symbol('a')]);},'error');" =
    some [(.notPair,1,1,0)] := by kernel_rfl

theorem weakKeyPhases : phases "assert.throws(TypeError,function(){new WeakMap([[Symbol.for('a'),9]]);},'error');" =
    some [(.add,1,1,1)] := by kernel_rfl

theorem counterEachPhases : phases "var counter=0;var setAdd=Set.prototype.add;Set.prototype.add=function(value){counter++;setAdd.call(this,value);};var s=new Set([2,2,1]);assert.sameValue(counter,3);assert.sameValue(s.size,2);" =
    some [(.complete,4,3,3)] := by kernel_rfl

theorem samePrototypePhases : phases "var set=WeakMap.prototype.set;var counter=0;WeakMap.prototype.set=function(value){counter++;return set.call(this,value);};var map=new WeakMap([]);assert.sameValue(Object.getPrototypeOf(map),WeakMap.prototype);assert(map instanceof WeakMap);assert.sameValue(counter,0);" =
    some [(.complete,1,0,0)] := by kernel_rfl

theorem nullSkip : accepted "Map.prototype.set=null;var m=new Map(null);assert.sameValue(m.size,0);assert.throws(TypeError,function(){new Map([]);},'error');" Program.both = true :=
  by kernel_rfl

theorem nullEnforced : accepted "Map.prototype.set=null;var m=new Map([]);assert.sameValue(m.size,0);" Program.both = false :=
  by kernel_rfl

theorem getterBeforeIterator : accepted "Object.defineProperty(Map.prototype,'set',{get:function(){throw new Test262Error();}});new Map(undefined);new Map(null);assert.throws(Test262Error,function(){new Map([]);},'error');" Program.both = true :=
  by kernel_rfl

theorem userGetter : accepted "function MyError(){}Object.defineProperty(Set.prototype,'add',{get:function(){throw new MyError();}});new Set(undefined);new Set(null);assert.throws(MyError,function(){new Set([]);},'error');" Program.both = true :=
  by kernel_rfl

theorem wrongGetter : accepted "Object.defineProperty(WeakSet.prototype,'add',{get:function(){throw new Test262Error();}});new WeakSet(undefined);new WeakSet(null);assert.throws(TypeError,function(){new WeakSet([]);},'error');" Program.both = false :=
  by kernel_rfl

theorem invalidPair : accepted "assert.throws(TypeError,function(){new Map([[3,4],8]);},'error');" Program.both = true :=
  by kernel_rfl

theorem weakPrimitiveEntry : accepted "assert.throws(TypeError,function(){new WeakMap([Symbol('a')]);},'error');" Program.both = true :=
  by kernel_rfl

theorem weakKey : accepted "assert.throws(TypeError,function(){new WeakMap([[Symbol.for('a'),9]]);},'error');" Program.both = true :=
  by kernel_rfl

theorem weakKeyOK : accepted "assert.throws(TypeError,function(){new WeakMap([[Symbol('a'),9]]);},'error');" Program.both = false :=
  by kernel_rfl

theorem loggedValues : accepted "var first=Symbol('k');var second=Symbol('k');var added=[];var realAdd=WeakSet.prototype.add;WeakSet.prototype.add=function(value){added.push(value);return realAdd.call(this,value);};var s=new WeakSet([second,Symbol.hasInstance,first]);assert.compareArray(added,[second,Symbol.hasInstance,first]);WeakSet.prototype.add=realAdd;" Program.helpers = true :=
  by kernel_rfl

theorem valuesSwapped : accepted "var first=Symbol('k');var second=Symbol('k');var added=[];var realAdd=WeakSet.prototype.add;WeakSet.prototype.add=function(value){added.push(value);return realAdd.call(this,value);};var s=new WeakSet([second,Symbol.hasInstance,first]);assert.compareArray(added,[first,Symbol.hasInstance,first]);WeakSet.prototype.add=realAdd;" Program.helpers = false :=
  by kernel_rfl

theorem valuesIndex : accepted "var first=Symbol('k');var second=Symbol('k');var added=[];var realAdd=WeakSet.prototype.add;WeakSet.prototype.add=function(value){added.push(value);return realAdd.call(this,value);};var s=new WeakSet([second,Symbol.hasInstance,first]);assert.sameValue(added[0],second);assert.sameValue(added.length,3);" Program.both = true :=
  by kernel_rfl

theorem record : accepted "var first={};var sym=Symbol('k');var set=WeakMap.prototype.set;var results=[];WeakMap.prototype.set=function(key,value){results.push({_this:this,key:key,value:value});return set.call(this,key,value);};var map=new WeakMap([[sym,8],[first,9],[Symbol.hasInstance,10],]);assert.sameValue(results[1].key,first);assert.sameValue(results[2].value,10);assert.sameValue(results[0]._this,map);assert.sameValue(results.length,3);" Program.both = true :=
  by kernel_rfl

theorem wrongRecord : accepted "var first={};var sym=Symbol('k');var set=WeakMap.prototype.set;var results=[];WeakMap.prototype.set=function(key,value){results.push({_this:this,key:key,value:value});return set.call(this,key,value);};var map=new WeakMap([[sym,8],[first,9],[Symbol.hasInstance,10],]);assert.sameValue(results[1].key,sym);" Program.both = false :=
  by kernel_rfl

theorem counterEach : accepted "var counter=0;var setAdd=Set.prototype.add;Set.prototype.add=function(value){counter++;setAdd.call(this,value);};var s=new Set([2,2,1]);assert.sameValue(counter,3);assert.sameValue(s.size,2);" Program.both = true :=
  by kernel_rfl

theorem iterationsVsKeys : accepted "var counter=0;var setAdd=Set.prototype.add;Set.prototype.add=function(value){counter++;setAdd.call(this,value);};var s=new Set([2,2,1]);assert.sameValue(counter,2);" Program.both = false :=
  by kernel_rfl

theorem wrapperOrder : accepted "var iterable=[[4,3],[7,8]];var mapSet=Map.prototype.set;var counter=0;var results=[];var _this=[];Map.prototype.set=function(k,v){counter++;results.push([k,v]);_this.push(this);mapSet.call(this,k,v);};var map=new Map(iterable);assert.compareArray(results[1],iterable[1]);assert.sameValue(_this[0],map);assert.sameValue(counter,2);" Program.helpers = true :=
  by kernel_rfl

theorem wrongOrder : accepted "var iterable=[[4,3],[7,8]];var mapSet=Map.prototype.set;var counter=0;var results=[];var _this=[];Map.prototype.set=function(k,v){counter++;results.push([k,v]);_this.push(this);mapSet.call(this,k,v);};var map=new Map(iterable);assert.compareArray(results[1],iterable[0]);" Program.helpers = false :=
  by kernel_rfl

theorem samePrototype : accepted "var set=WeakMap.prototype.set;var counter=0;WeakMap.prototype.set=function(value){counter++;return set.call(this,value);};var map=new WeakMap([]);assert.sameValue(Object.getPrototypeOf(map),WeakMap.prototype);assert(map instanceof WeakMap);assert.sameValue(counter,0);" Program.both = true :=
  by kernel_rfl

theorem wrongParent : accepted "var set=WeakMap.prototype.set;var counter=0;WeakMap.prototype.set=function(value){counter++;return set.call(this,value);};var map=new WeakMap([]);assert(map instanceof Map);" Program.both = false :=
  by kernel_rfl

theorem badArgs : accepted "var first={};var sym=Symbol('k');var set=WeakMap.prototype.set;var results=[];WeakMap.prototype.set=function(key,value){results.push({_this:this,key:key,value:value});return set.call(this,value,key);};var map=new WeakMap([[sym,8],[first,9],[Symbol.hasInstance,10],]);assert.sameValue(results.length,3);" Program.both = false :=
  by kernel_rfl

theorem lineBreak : accepted "var counter=0;var setAdd=Set.prototype.add;Set.prototype.add=function(value){counter/*\n*/++;setAdd.call(this,value);};var s=new Set([2,2,1]);assert.sameValue(counter,3);" Program.both = false :=
  by kernel_rfl

theorem missingHelper : accepted "var first=Symbol('k');var second=Symbol('k');var added=[];var realAdd=WeakSet.prototype.add;WeakSet.prototype.add=function(value){added.push(value);return realAdd.call(this,value);};var s=new WeakSet([second,Symbol.hasInstance,first]);assert.compareArray(added,[second,Symbol.hasInstance,first]);WeakSet.prototype.add=realAdd;" Program.both = false :=
  by kernel_rfl

theorem unknownTail : accepted "assert.throws(TypeError,function(){new Set([]);},'error');throw new Error();" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedAdder
