import Test262IteratorBox
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorBox.Driver.entered
#print axioms JsProof.Test262.IteratorBox.Driver.request
#print axioms JsProof.Test262.IteratorBox.Driver.asked
#print axioms JsProof.Test262.IteratorBox.Driver.started
#print axioms JsProof.Test262.IteratorBox.Driver.selected
#print axioms JsProof.Test262.IteratorBox.Driver.opened
#print axioms JsProof.Test262.IteratorBox.Driver.compared
#print axioms JsProof.Test262.IteratorBox.Driver.rejected
#print axioms JsProof.Test262.IteratorBox.installed
#print axioms JsProof.Test262.IteratorBox.constructed
#print axioms JsProof.Test262.IteratorBox.shifted_eq
#print axioms JsProof.Test262.IteratorBox.generated
#print axioms JsProof.Test262.IteratorBox.receiver_observed
#print axioms JsProof.Test262.IteratorBox.getter_set
#print axioms JsProof.Test262.IteratorBox.primitive_map
#print axioms JsProof.Test262.IteratorBox.rejects_primitive
#print axioms JsProof.Test262.IteratorBox.number_fails
#print axioms JsProof.Test262.IteratorBox.unwrapped
#print axioms JsProof.Test262.IteratorBox.prepared
#print axioms JsProof.Test262.IteratorBox.started
#print axioms JsProof.Test262.IteratorBox.flatten_iff
#print axioms JsProof.Test262.IteratorBox.rejected_unchanged
#print axioms JsProof.Test262.IteratorBox.probed
#print axioms JsProof.Test262.IteratorBox.from_iff
#print axioms JsProof.Test262.IteratorBox.run_iff
#print axioms JsProof.Test262.IteratorBox.Passed.unique
#print axioms JsProof.Test262.IteratorBox.check_iff
#print axioms JsProof.Test262.IteratorBox.both_iff
#print axioms JsProof.Test262.IteratorBox.passBoth
#print axioms JsProof.Test262.IteratorBox.lexAll
#print axioms JsProof.Test262.IteratorBox.parse
#print axioms JsProof.Test262.IteratorBox.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem numeric : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this>>>0;while(i<target){yield i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){for(let unused of g().flatMap(v=>0));});let iter=g().flatMap(v=>new Number(2));assert.compareArray(Array.from(iter),[0,1]);" = true :=
  by kernel_rfl

theorem stringPoints : accepted "function* g(){yield true;}assert.throws(TypeError,function(){for(let unused of g().flatMap(v=>'k'));});let iter=g().flatMap(v=>new String('\\ud83d\\ude00q'));assert.compareArray(Array.from(iter),['\\ud83d\\ude00','q']);" = true :=
  by kernel_rfl

theorem modeAndGetter : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this>>>0;while(i<target){yield i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){Iterator.from(0);});assert.compareArray(Array.from(Iterator.from(new Number(1))),[0]);assert.compareArray(Array.from(Iterator.from('j')),['j']);const originalStringIterator=String.prototype[Symbol.iterator];let observedType;Object.defineProperty(String.prototype,Symbol.iterator,{get(){'use strict';observedType=typeof this;return originalStringIterator;}});Iterator.from('x');assert.sameValue(observedType,'string');Iterator.from(new String('y'));assert.sameValue(observedType,'object');" = true :=
  by kernel_rfl

theorem wrongType : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this>>>0;while(i<target){yield i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){Iterator.from(0);});assert.compareArray(Array.from(Iterator.from(new Number(1))),[0]);assert.compareArray(Array.from(Iterator.from('j')),['j']);const originalStringIterator=String.prototype[Symbol.iterator];let observedType;Object.defineProperty(String.prototype,Symbol.iterator,{get(){'use strict';observedType=typeof this;return originalStringIterator;}});Iterator.from('x');assert.sameValue(observedType,'object');Iterator.from(new String('y'));assert.sameValue(observedType,'object');" = false :=
  by kernel_rfl

theorem escaped : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this>>>0;while(i<target){yield i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){Iterator.from(0);});assert.compareArray(Array.from(Iterator.from(new Number(1))),[0]);assert.compareArray(Array.from(Iterator.from('j')),['j']);const originalStringIterator=String.prototype[Symbol.iterator];let observedType;Object.defineProperty(String.prototype,Symbol.iterator,{get(){'use\\x20strict';observedType=typeof this;return originalStringIterator;}});Iterator.from('x');assert.sameValue(observedType,'string');Iterator.from(new String('y'));assert.sameValue(observedType,'object');" = false :=
  by kernel_rfl

theorem splitOperator : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this> >>0;while(i<target){yield i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){for(let unused of g().flatMap(v=>0));});let iter=g().flatMap(v=>new Number(2));assert.compareArray(Array.from(iter),[0,1]);" = false :=
  by kernel_rfl

theorem wrongRange : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this>>>0;while(i<target){yield i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){for(let unused of g().flatMap(v=>0));});let iter=g().flatMap(v=>new Number(2));assert.compareArray(Array.from(iter),[0,1,2]);" = false :=
  by kernel_rfl

theorem splitYield : accepted "function* g(){yield true;}Number.prototype[Symbol.iterator]=function*(){let i=0;let target=this>>>0;while(i<target){yield /*\n*/ i;++i;}};assert.compareArray(Array.from(1.6),[0]);assert.throws(TypeError,function(){for(let unused of g().flatMap(v=>0));});let iter=g().flatMap(v=>new Number(2));assert.compareArray(Array.from(iter),[0,1]);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorBox
