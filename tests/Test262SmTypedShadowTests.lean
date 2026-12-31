import Test262SmTypedShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedShadow.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : counter ⟨4,.data 0,4⟩ = true := by kernel_rfl
example : checkCopy ⟨1,.data 15,4,3⟩ = true := by kernel_rfl
example : counter ⟨4096,.poison,4096⟩ = true := by kernel_rfl
example : counter ⟨2,.poison,0⟩ = false := by kernel_rfl
example : counter ⟨9,.data 2,2⟩ = false := by kernel_rfl
example : counter ⟨4097,.data 0,4097⟩ = false := by kernel_rfl
example : checkCopy ⟨2,.data 0,4,3⟩ = false := by kernel_rfl

example : inspect "function testIterationCount(iterator,expectedLength){for(let i=0;i<expectedLength;i++)assert.sameValue(iterator.next().done,false);assert.sameValue(iterator.next().done,true);}\nlet i8Array=new Int8Array(2);Object.defineProperty(i8Array,'length',{value:9});let i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,2);\ni8Array=new Int8Array();Object.defineProperty(i8Array,'length',{get(){throw TypeError;}});i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,0);\ni8Array=new Uint8Array(2);Object.defineProperty(i8Array,'length',{value:20});(new Uint8Array(5)).set(i8Array,3);\nlet g2=$262.createRealm().global;i8Array=new Int8Array(3);Object.defineProperty(i8Array,'length',{value:0});let iterator=i8Array[Symbol.iterator]();iterator.next=g2.Array.prototype[Symbol.iterator]().next;testIterationCount(iterator,3);" = some true := by kernel_rfl
example : inspect "function testIterationCount(iterator,expectedLength){for(let i=0;i<expectedLength;i++)assert.sameValue(iterator.next().done,false);assert.sameValue(iterator.next().done,true);}\nlet i8Array=new Int8Array(2);Object.defineProperty(i8Array,'length',{value:9});let i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,9);\ni8Array=new Int8Array();Object.defineProperty(i8Array,'length',{get(){throw TypeError;}});i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,0);\ni8Array=new Uint8Array(2);Object.defineProperty(i8Array,'length',{value:20});(new Uint8Array(5)).set(i8Array,3);\nlet g2=$262.createRealm().global;i8Array=new Int8Array(3);Object.defineProperty(i8Array,'length',{value:0});let iterator=i8Array[Symbol.iterator]();iterator.next=g2.Array.prototype[Symbol.iterator]().next;testIterationCount(iterator,3);" = some false := by kernel_rfl
example : inspect "function testIterationCount(iterator,expectedLength){for(let i=0;i<expectedLength;i++)assert.sameValue(iterator.next().done,false);assert.sameValue(iterator.next().done,true);}\nlet i8Array=new Int8Array(2);Object.defineProperty(i8Array,'length',{value:9});let i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,2);\ni8Array=new Int8Array();Object.defineProperty(i8Array,'length',{get(){throw TypeError;}});i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,0);\ni8Array=new Uint8Array(2);Object.defineProperty(i8Array,'length',{value:20});(new Uint8Array(5)).set(i8Array,4);\nlet g2=$262.createRealm().global;i8Array=new Int8Array(3);Object.defineProperty(i8Array,'length',{value:0});let iterator=i8Array[Symbol.iterator]();iterator.next=g2.Array.prototype[Symbol.iterator]().next;testIterationCount(iterator,3);" = some false := by kernel_rfl
example : inspect "function testIterationCount(iterator,expectedLength){for(let i=0;i<expectedLength;i++)assert.sameValue(iterator.next().done,false);assert.sameValue(iterator.next().done,true);}\nlet i8Array=new Int8Array(2);Object.defineProperty(i8Array,'length',{value:9});let i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,2);\ni8Array=new Int8Array();Object.defineProperty(i8Array,'length',{get(){throw new TypeError();}});i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,0);\ni8Array=new Uint8Array(2);Object.defineProperty(i8Array,'length',{value:20});(new Uint8Array(5)).set(i8Array,3);\nlet g2=$262.createRealm().global;i8Array=new Int8Array(3);Object.defineProperty(i8Array,'length',{value:0});let iterator=i8Array[Symbol.iterator]();iterator.next=g2.Array.prototype[Symbol.iterator]().next;testIterationCount(iterator,3);" = none := by kernel_rfl
example : inspect "function testIterationCount(iterator,expectedLength){for(let i=0;i<expectedLength;i\n++)assert.sameValue(iterator.next().done,false);assert.sameValue(iterator.next().done,true);}\nlet i8Array=new Int8Array(2);Object.defineProperty(i8Array,'length',{value:9});let i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,2);\ni8Array=new Int8Array();Object.defineProperty(i8Array,'length',{get(){throw TypeError;}});i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,0);\ni8Array=new Uint8Array(2);Object.defineProperty(i8Array,'length',{value:20});(new Uint8Array(5)).set(i8Array,3);\nlet g2=$262.createRealm().global;i8Array=new Int8Array(3);Object.defineProperty(i8Array,'length',{value:0});let iterator=i8Array[Symbol.iterator]();iterator.next=g2.Array.prototype[Symbol.iterator]().next;testIterationCount(iterator,3);" = none := by kernel_rfl
example : inspect "function testIterationCount(iterator,expectedLength){for(let i=0;i<expectedLength;i++)assert.sameValue(iterator.next().done,false);assert.sameValue(iterator.next().done,true);}\nlet i8Array=new Int8Array(2);Object.defineProperty(i8Array,'length',{value:9});let i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,2);\ni8Array=new Int8Array();Object.defineProperty(i8Array,'length',{get(){throw\nTypeError;}});i8Iterator=i8Array[Symbol.iterator]();testIterationCount(i8Iterator,0);\ni8Array=new Uint8Array(2);Object.defineProperty(i8Array,'length',{value:20});(new Uint8Array(5)).set(i8Array,3);\nlet g2=$262.createRealm().global;i8Array=new Int8Array(3);Object.defineProperty(i8Array,'length',{value:0});let iterator=i8Array[Symbol.iterator]();iterator.next=g2.Array.prototype[Symbol.iterator]().next;testIterationCount(iterator,3);" = none := by kernel_rfl

end JsProof.Test262.SmTypedShadow.Tests

#print axioms JsProof.Test262.SmTypedShadow.Mask
#print axioms JsProof.Test262.SmTypedShadow.slot
#print axioms JsProof.Test262.SmTypedShadow.iterSlot
#print axioms JsProof.Test262.SmTypedShadow.iterId
#print axioms JsProof.Test262.SmTypedShadow.Mask.fields
#print axioms JsProof.Test262.SmTypedShadow.Mask.requested
#print axioms JsProof.Test262.SmTypedShadow.Mask.desc
#print axioms JsProof.Test262.SmTypedShadow.Mask.out
#print axioms JsProof.Test262.SmTypedShadow.holder
#print axioms JsProof.Test262.SmTypedShadow.inherited
#print axioms JsProof.Test262.SmTypedShadow.iterProto
#print axioms JsProof.Test262.SmTypedShadow.iterator
#print axioms JsProof.Test262.SmTypedShadow.remote
#print axioms JsProof.Test262.SmTypedShadow.shadow
#print axioms JsProof.Test262.SmTypedShadow.graph
#print axioms JsProof.Test262.SmTypedShadow.initial
#print axioms JsProof.Test262.SmTypedShadow.after
#print axioms JsProof.Test262.SmTypedShadow.donor
#print axioms JsProof.Test262.SmTypedShadow.inspect
#print axioms JsProof.Test262.SmTypedShadow.hooks
#print axioms JsProof.Test262.SmTypedShadow.Defined
#print axioms JsProof.Test262.SmTypedShadow.defined
#print axioms JsProof.Test262.SmTypedShadow.secondary
#print axioms JsProof.Test262.SmTypedShadow.Defined.read
#print axioms JsProof.Test262.SmTypedShadow.iteratorId
#print axioms JsProof.Test262.SmTypedShadow.rewritten
#print axioms JsProof.Test262.SmTypedShadow.state
#print axioms JsProof.Test262.SmTypedShadow.entry
#print axioms JsProof.Test262.SmTypedShadow.Next
#print axioms JsProof.Test262.SmTypedShadow.Replaced
#print axioms JsProof.Test262.SmTypedShadow.replaced
#print axioms JsProof.Test262.SmTypedShadow.next
#print axioms JsProof.Test262.SmTypedShadow.active
#print axioms JsProof.Test262.SmTypedShadow.Ready
#print axioms JsProof.Test262.SmTypedShadow.ready
#print axioms JsProof.Test262.SmTypedShadow.World
#print axioms JsProof.Test262.SmTypedShadow.Observed
#print axioms JsProof.Test262.SmTypedShadow.read
#print axioms JsProof.Test262.SmTypedShadow.seen
#print axioms JsProof.Test262.SmTypedShadow.Tested
#print axioms JsProof.Test262.SmTypedShadow.Tested.post
#print axioms JsProof.Test262.SmTypedShadow.tested
#print axioms JsProof.Test262.SmTypedShadow.count
#print axioms JsProof.Test262.SmTypedShadow.Counter
#print axioms JsProof.Test262.SmTypedShadow.snap
#print axioms JsProof.Test262.SmTypedShadow.cells
#print axioms JsProof.Test262.SmTypedShadow.values
#print axioms JsProof.Test262.SmTypedShadow.width
#print axioms JsProof.Test262.SmTypedShadow.zero
#print axioms JsProof.Test262.SmTypedShadow.walk
#print axioms JsProof.Test262.SmTypedShadow.Counted
#print axioms JsProof.Test262.SmTypedShadow.Counted.exact
#print axioms JsProof.Test262.SmTypedShadow.Counted.kept
#print axioms JsProof.Test262.SmTypedShadow.counter
#print axioms JsProof.Test262.SmTypedShadow.counter_iff
#print axioms JsProof.Test262.SmTypedShadow.Copy
#print axioms JsProof.Test262.SmTypedShadow.src
#print axioms JsProof.Test262.SmTypedShadow.dst
#print axioms JsProof.Test262.SmTypedShadow.result
#print axioms JsProof.Test262.SmTypedShadow.checkCopy
#print axioms JsProof.Test262.SmTypedShadow.Copied
#print axioms JsProof.Test262.SmTypedShadow.copy_iff
#print axioms JsProof.Test262.SmTypedShadow.Copied.image
#print axioms JsProof.Test262.SmTypedShadow.Copied.tooLarge
#print axioms JsProof.Test262.SmTypedShadow.piece
#print axioms JsProof.Test262.SmTypedShadow.scheme
#print axioms JsProof.Test262.SmTypedShadow.lex
#print axioms JsProof.Test262.SmTypedShadow.Program
#print axioms JsProof.Test262.SmTypedShadow.callNext
#print axioms JsProof.Test262.SmTypedShadow.countFn
#print axioms JsProof.Test262.SmTypedShadow.sized
#print axioms JsProof.Test262.SmTypedShadow.make
#print axioms JsProof.Test262.SmTypedShadow.iterate
#print axioms JsProof.Test262.SmTypedShadow.check
#print axioms JsProof.Test262.SmTypedShadow.parse
#print axioms JsProof.Test262.SmTypedShadow.approved
#print axioms JsProof.Test262.SmTypedShadow.Runs
#print axioms JsProof.Test262.SmTypedShadow.approved_iff
#print axioms JsProof.Test262.SmTypedShadow.Pass
#print axioms JsProof.Test262.SmTypedShadow.verified
#print axioms JsProof.Test262.SmTypedShadow.Pass.replay
