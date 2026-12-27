import Test262KeyedEffects
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.KeyedEffects.lexAll
#print axioms JsProof.Test262.KeyedEffects.parse
#print axioms JsProof.Test262.KeyedEffects.Program.both
#print axioms JsProof.Test262.KeyedEffects.Program.helpers
#print axioms JsProof.Test262.KeyedEffects.pushed
#print axioms JsProof.Test262.KeyedEffects.apply_iff
#print axioms JsProof.Test262.KeyedEffects.edits_iff
#print axioms JsProof.Test262.KeyedEffects.PerformedAll.valid
#print axioms JsProof.Test262.KeyedEffects.always_throws
#print axioms JsProof.Test262.KeyedEffects.nan_search
#print axioms JsProof.Test262.KeyedEffects.branch_sound
#print axioms JsProof.Test262.KeyedEffects.has_sound
#print axioms JsProof.Test262.KeyedEffects.end_getter
#print axioms JsProof.Test262.KeyedEffects.value_getter
#print axioms JsProof.Test262.KeyedEffects.counted_calls
#print axioms JsProof.Test262.KeyedEffects.return_called
#print axioms JsProof.Test262.KeyedEffects.close_counted
#print axioms JsProof.Test262.KeyedEffects.Probed.valid
#print axioms JsProof.Test262.KeyedEffects.opened_valid
#print axioms JsProof.Test262.KeyedEffects.next_valid
#print axioms JsProof.Test262.KeyedEffects.close_live
#print axioms JsProof.Test262.KeyedEffects.step_live
#print axioms JsProof.Test262.KeyedEffects.runs_live
#print axioms JsProof.Test262.KeyedEffects.getter_valid
#print axioms JsProof.Test262.KeyedEffects.get_valid
#print axioms JsProof.Test262.KeyedEffects.conversion_frame
#print axioms JsProof.Test262.KeyedEffects.call_valid
#print axioms JsProof.Test262.KeyedEffects.attempt_valid
#print axioms JsProof.Test262.KeyedEffects.finish_frame
#print axioms JsProof.Test262.KeyedEffects.ordinary_valid
#print axioms JsProof.Test262.KeyedEffects.exotic_valid
#print axioms JsProof.Test262.KeyedEffects.number_valid
#print axioms JsProof.Test262.KeyedEffects.acquire_iff
#print axioms JsProof.Test262.KeyedEffects.size_valid
#print axioms JsProof.Test262.KeyedEffects.Acquired.valid
#print axioms JsProof.Test262.KeyedEffects.Acquired.read_order
#print axioms JsProof.Test262.KeyedEffects.build_iff
#print axioms JsProof.Test262.KeyedEffects.Built.valid
#print axioms JsProof.Test262.KeyedEffects.drive_sound
#print axioms JsProof.Test262.KeyedEffects.Driven.valid
#print axioms JsProof.Test262.KeyedEffects.actual_table
#print axioms JsProof.Test262.KeyedEffects.array_iff
#print axioms JsProof.Test262.KeyedEffects.answer_iff
#print axioms JsProof.Test262.KeyedEffects.secondary_iff
#print axioms JsProof.Test262.KeyedEffects.exercise_sound
#print axioms JsProof.Test262.KeyedEffects.Observed.valid
#print axioms JsProof.Test262.KeyedEffects.complete_sound
#print axioms JsProof.Test262.KeyedEffects.accept_sound
#print axioms JsProof.Test262.KeyedEffects.separate
#print axioms JsProof.Test262.KeyedEffects.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem earlyClose : accepted "const iter={a:[9],nextCalls:0,returnCalls:0,next(){const done=this.nextCalls>=this.a.length;const value=this.a[this.nextCalls];this.nextCalls++;return{done,value};},return(){this.returnCalls++;return this;},};const setlike={size:iter.a.length,has(v){return iter.a.includes(v);},keys(){return iter;},};assert.sameValue(new Set([6]).isSupersetOf(setlike),false);assert.sameValue(iter.nextCalls,1);assert.sameValue(iter.returnCalls,1);iter.nextCalls=iter.returnCalls=0;" Program.both = true :=
  by kernel_rfl

theorem exhaust : accepted "const iter={a:[9],nextCalls:0,returnCalls:0,next(){const done=this.nextCalls>=this.a.length;const value=this.a[this.nextCalls];this.nextCalls++;return{done,value};},return(){this.returnCalls++;return this;},};const setlike={size:iter.a.length,has(v){return iter.a.includes(v);},keys(){return iter;},};assert.sameValue(new Set([5,9]).isSupersetOf(setlike),true);assert.sameValue(iter.nextCalls,2);assert.sameValue(iter.returnCalls,0);iter.nextCalls=iter.returnCalls=0;" Program.both = true :=
  by kernel_rfl

theorem reset : accepted "const iter={a:[9],nextCalls:0,returnCalls:0,next(){const done=this.nextCalls>=this.a.length;const value=this.a[this.nextCalls];this.nextCalls++;return{done,value};},return(){this.returnCalls++;return this;},};const setlike={size:iter.a.length,has(v){return iter.a.includes(v);},keys(){return iter;},};assert.sameValue(new Set([6]).isSupersetOf(setlike),false);assert.sameValue(iter.nextCalls,1);assert.sameValue(iter.returnCalls,1);iter.nextCalls=iter.returnCalls=0;assert.sameValue(new Set([5,9]).isSupersetOf(setlike),true);assert.sameValue(iter.nextCalls,2);assert.sameValue(iter.returnCalls,0);iter.nextCalls=iter.returnCalls=0;" Program.both = true :=
  by kernel_rfl

theorem wrongNext : accepted "const iter={a:[9],nextCalls:0,returnCalls:0,next(){const done=this.nextCalls>=this.a.length;const value=this.a[this.nextCalls];this.nextCalls++;return{done,value};},return(){this.returnCalls++;return this;},};const setlike={size:iter.a.length,has(v){return iter.a.includes(v);},keys(){return iter;},};assert.sameValue(new Set([5,9]).isSupersetOf(setlike),true);assert.sameValue(iter.nextCalls,1);assert.sameValue(iter.returnCalls,0);iter.nextCalls=iter.returnCalls=0;" Program.both = false :=
  by kernel_rfl

theorem wrongReturn : accepted "const iter={a:[9],nextCalls:0,returnCalls:0,next(){const done=this.nextCalls>=this.a.length;const value=this.a[this.nextCalls];this.nextCalls++;return{done,value};},return(){this.returnCalls++;return this;},};const setlike={size:iter.a.length,has(v){return iter.a.includes(v);},keys(){return iter;},};assert.sameValue(new Set([6]).isSupersetOf(setlike),false);assert.sameValue(iter.nextCalls,1);assert.sameValue(iter.returnCalls,0);iter.nextCalls=iter.returnCalls=0;" Program.both = false :=
  by kernel_rfl

theorem orderedProbe : accepted "let observedOrder=[];class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(v){observedOrder.push(\"p\");return [4].indexOf(v)!==-1;};}get keys(){observedOrder.push(\"k\");return function(){throw new Test262Error(\"stop\");};}}{observedOrder=[];const s1=new Set([4]);const s2=new MySetLike();const result=s1.isSubsetOf(s2);const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"p\"];assert.sameValue(result,true);assert.compareArray(observedOrder,expectedOrder);}" Program.helpers = true :=
  by kernel_rfl

theorem wrongCoercion : accepted "let observedOrder=[];class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(v){observedOrder.push(\"p\");return [4].indexOf(v)!==-1;};}get keys(){observedOrder.push(\"k\");return function(){throw new Test262Error(\"stop\");};}}{observedOrder=[];const s1=new Set([4]);const s2=new MySetLike();const result=s1.isSubsetOf(s2);const expectedOrder=[\"m\",\"s\",\"h\",\"k\",\"p\"];assert.sameValue(result,true);assert.compareArray(observedOrder,expectedOrder);}" Program.helpers = false :=
  by kernel_rfl

theorem orderedKeys : accepted "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(v){observedOrder.push(\"p\");return [4].indexOf(v)!==-1;};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\"];assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}" Program.helpers = true :=
  by kernel_rfl

theorem terminalNoValue : accepted "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(v){observedOrder.push(\"p\");return [4].indexOf(v)!==-1;};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\",\"v\"];assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}" Program.helpers = false :=
  by kernel_rfl

theorem snapshot : accepted "const baseSet=new Set([8,4]);function mutatingIterator(){let index=0;let values=[8];return{next(){if(index===0){baseSet.delete(4);baseSet.add(3);}return{done:index>=values.length,value:values[index++],};},};}const evilSetLike={size:1,get has(){baseSet.add(1);return function(){throw new Test262Error(\"stop\");};},keys(){return mutatingIterator();},};const combined=baseSet.difference(evilSetLike);const expectedCombined=[4,1];assert.compareArray([...combined],expectedCombined);const expectedNewBase=[8,1,3];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = true :=
  by kernel_rfl

theorem wrongAnswer : accepted "const baseSet=new Set([8,4]);function mutatingIterator(){let index=0;let values=[8];return{next(){if(index===0){baseSet.delete(4);baseSet.add(3);}return{done:index>=values.length,value:values[index++],};},};}const evilSetLike={size:1,get has(){baseSet.add(1);return function(){throw new Test262Error(\"stop\");};},keys(){return mutatingIterator();},};const combined=baseSet.difference(evilSetLike);const expectedCombined=[1,3];assert.compareArray([...combined],expectedCombined);const expectedNewBase=[8,1,3];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = false :=
  by kernel_rfl

theorem wrongBase : accepted "const baseSet=new Set([8,4]);function mutatingIterator(){let index=0;let values=[8];return{next(){if(index===0){baseSet.delete(4);baseSet.add(3);}return{done:index>=values.length,value:values[index++],};},};}const evilSetLike={size:1,get has(){baseSet.add(1);return function(){throw new Test262Error(\"stop\");};},keys(){return mutatingIterator();},};const combined=baseSet.difference(evilSetLike);const expectedCombined=[4,1];assert.compareArray([...combined],expectedCombined);const expectedNewBase=[8,1,4];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = false :=
  by kernel_rfl

theorem reinsert : accepted "const baseSet=new Set([8,4]);const evilSetLike={size:2,has(v){if(v===8){baseSet.delete(4);baseSet.add(5);return false;}if(v===5){return false;}throw new Test262Error(\"stop\");},*keys(){throw new Test262Error(\"stop\");},};const result=baseSet.isDisjointFrom(evilSetLike);assert.sameValue(result,true);const expectedNewBase=[8,5];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = true :=
  by kernel_rfl

theorem resume : accepted "const baseSet=new Set([8,4]);const evilSetLike={size:2,has(v){throw new Test262Error(\"stop\");},*keys(){yield 8;baseSet.delete(4);baseSet.add(6);yield 6;},};const result=baseSet.isSupersetOf(evilSetLike);assert.sameValue(result,true);const expectedNewBase=[8,6];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = true :=
  by kernel_rfl

theorem unexpectedEffect : accepted "const baseSet=new Set([8,4]);const evilSetLike={size:2,has(v){throw new Test262Error(\"stop\");},*keys(){yield 9;baseSet.delete(4);baseSet.add(6);yield 6;},};const result=baseSet.isSupersetOf(evilSetLike);assert.sameValue(result,true);const expectedNewBase=[8,6];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = false :=
  by kernel_rfl

theorem asi : accepted "const baseSet=new Set([8,4]);const evilSetLike={size:2,has(v){throw new Test262Error(\"stop\");},*keys(){yield\n8;baseSet.delete(4);baseSet.add(6);yield 6;},};const result=baseSet.isSupersetOf(evilSetLike);assert.sameValue(result,true);const expectedNewBase=[8,6];assert.compareArray([...baseSet],expectedNewBase);" Program.helpers = false :=
  by kernel_rfl

theorem tail : accepted "const baseSet=new Set([8,4]);const evilSetLike={size:2,has(v){throw new Test262Error(\"stop\");},*keys(){yield 8;baseSet.delete(4);baseSet.add(6);yield 6;},};const result=baseSet.isSupersetOf(evilSetLike);assert.sameValue(result,true);const expectedNewBase=[8,6];assert.compareArray([...baseSet],expectedNewBase);true;" Program.helpers = false :=
  by kernel_rfl

theorem mode : accepted "const baseSet=new Set([8,4]);const evilSetLike={size:2,has(v){if(v===8){baseSet.delete(4);baseSet.add(5);return false;}if(v===5){return false;}throw new Test262Error(\"stop\");},*keys(){throw new Test262Error(\"stop\");},};const result=baseSet.isDisjointFrom(evilSetLike);assert.sameValue(result,true);const expectedNewBase=[8,5];assert.compareArray([...baseSet],expectedNewBase);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedEffects

/-! The two scopes for expectedOrder remain distinct. -/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace JsProof.Test262.KeyedEffects.Binding

def probe (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).any Program.helpers
  | _ => false

theorem sharedEvents : probe "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(){throw new Test262Error('skip');};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\"];{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}{observedOrder=[];const s1=new Set([4]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[4]);assert.compareArray(observedOrder,expectedOrder);}" = true := by kernel_rfl

theorem sharedBindingMissing : probe "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(){throw new Test262Error('skip');};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}" = false := by kernel_rfl

theorem sharedWrongOrder : probe "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(){throw new Test262Error('skip');};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"n\",\"q\",\"c\",\"d\",\"v\",\"c\",\"d\"];{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}{observedOrder=[];const s1=new Set([4]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[4]);assert.compareArray(observedOrder,expectedOrder);}" = false := by kernel_rfl

theorem sharedShadow : probe "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(){throw new Test262Error('skip');};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\"];{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\"];assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}" = false := by kernel_rfl

theorem sharedLogMustReset : probe "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(){throw new Test262Error('skip');};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\"];{const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}{observedOrder=[];const s1=new Set([4]);const s2=new MySetLike();const combined=s1.union(s2);assert.compareArray([...combined],[4]);assert.compareArray(observedOrder,expectedOrder);}" = false := by kernel_rfl

theorem localEvents : probe "let observedOrder=[];function observableIterator(){let values=[4];let index=0;return{get next(){observedOrder.push(\"n\");return function(){observedOrder.push(\"c\");return{get done(){observedOrder.push(\"d\");return index>=values.length;},get value(){observedOrder.push(\"v\");return values[index++];},};};},};}class MySetLike{get size(){observedOrder.push(\"s\");return{valueOf:function(){observedOrder.push(\"m\");return 1;},};}get has(){observedOrder.push(\"h\");return function(){throw new Test262Error('skip');};}get keys(){observedOrder.push(\"k\");return function(){observedOrder.push(\"q\");return observableIterator();};}}{observedOrder=[];const s1=new Set([8]);const s2=new MySetLike();const combined=s1.union(s2);const expectedOrder=[\"s\",\"m\",\"h\",\"k\",\"q\",\"n\",\"c\",\"d\",\"v\",\"c\",\"d\"];assert.compareArray([...combined],[8,4]);assert.compareArray(observedOrder,expectedOrder);}" = true := by kernel_rfl

#print axioms JsProof.Test262.KeyedEffects.Binding.probe
#print axioms JsProof.Test262.KeyedEffects.Binding.sharedEvents
#print axioms JsProof.Test262.KeyedEffects.Binding.localEvents

end JsProof.Test262.KeyedEffects.Binding
