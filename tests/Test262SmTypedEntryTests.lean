import Test262SmTypedEntry
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedEntry.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved (.plain []) = false := by kernel_rfl
example : (primitive (.symbol 0)).attach [] ⟨0,⟨.int8,1,0,some 2⟩,.live 2⟩ = none := by kernel_rfl
example : TypedArrayWrite.scalar true (.big (-4)) = some (.normal (.big (-4))) := by kernel_rfl
example : JsProof.Objects.TypedArrays.Static.opened (.object 42) = .capture 42 := by kernel_rfl
example : JsProof.Objects.TypedArrays.Static.opened (.symbol 42) = .stop .openIt .typeError := by kernel_rfl
example : inspect "let primitives=[2,false,undefined,null,'idea',Symbol.iterator];for(let ctor of typedArrayConstructors){for(let primitive of primitives){let arg={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>{new ctor(arg);});}}" = some true := by kernel_rfl
example : inspect "const testArray=[1n];for(const constructor of anyTypedArrayConstructors){assert.throws(TypeError,()=>new constructor(testArray));assert.throws(TypeError,()=>new constructor(testArray.values()));}" = some true := by kernel_rfl
example : inspect "let primitives=[2,false,undefined,null,'idea',Symbol.iterator];for(let ctor of typedArrayConstructors){for(let primitive of primitives){let arg={[Symbol.iterator](){return\nprimitive;}};assert.throws(TypeError,()=>{new ctor(arg);});}}" = none := by kernel_rfl
example : inspect "const testArray=[1];for(const constructor of anyTypedArrayConstructors){assert.throws(TypeError,()=>new constructor(testArray));assert.throws(TypeError,()=>new constructor(testArray.values()));}" = none := by kernel_rfl
example : inspect "const testArray=[1nx];for(const constructor of anyTypedArrayConstructors){assert.throws(TypeError,()=>new constructor(testArray));assert.throws(TypeError,()=>new constructor(testArray.values()));}" = none := by kernel_rfl
example : inspect "const testArray=[1n];for(const constructor of anyTypedArrayConstructors){assert.throws(TypeError,()=>new constructor(testArray));assert.throws(TypeError,()=>new constructor(testArray.entries()));}" = none := by kernel_rfl
example : inspect "let primitives=[{}];" = none := by kernel_rfl
example : inspect "let primitives=[];" = none := by kernel_rfl

end JsProof.Test262.SmTypedEntry.Tests

#print axioms JsProof.Test262.SmTypedEntry.symbol
#print axioms JsProof.Test262.SmTypedEntry.method
#print axioms JsProof.Test262.SmTypedEntry.arg
#print axioms JsProof.Test262.SmTypedEntry.CallsMade
#print axioms JsProof.Test262.SmTypedEntry.initial
#print axioms JsProof.Test262.SmTypedEntry.source
#print axioms JsProof.Test262.SmTypedEntry.enter
#print axioms JsProof.Test262.SmTypedEntry.primitive
#print axioms JsProof.Test262.SmTypedEntry.fresh
#print axioms JsProof.Test262.SmTypedEntry.returned
#print axioms JsProof.Test262.SmTypedEntry.invalid
#print axioms JsProof.Test262.SmTypedEntry.Stopped
#print axioms JsProof.Test262.SmTypedEntry.stopped
#print axioms JsProof.Test262.SmTypedEntry.uncaught_at_open
#print axioms JsProof.Test262.SmTypedEntry.Atom
#print axioms JsProof.Test262.SmTypedEntry.Atom.value
#print axioms JsProof.Test262.SmTypedEntry.Atom.stopped
#print axioms JsProof.Test262.SmTypedEntry.Step
#print axioms JsProof.Test262.SmTypedEntry.paired
#print axioms JsProof.Test262.SmTypedEntry.caught
#print axioms JsProof.Test262.SmTypedEntry.Inner
#print axioms JsProof.Test262.SmTypedEntry.Nested
#print axioms JsProof.Test262.SmTypedEntry.nested
#print axioms JsProof.Test262.SmTypedEntry.Nested.count
#print axioms JsProof.Test262.SmTypedEntry.Nested.each
#print axioms JsProof.Test262.SmTypedEntry.PrimitiveCases
#print axioms JsProof.Test262.SmTypedEntry.primitive_iff
#print axioms JsProof.Test262.SmTypedEntry.Event
#print axioms JsProof.Test262.SmTypedEntry.State
#print axioms JsProof.Test262.SmTypedEntry.Memory
#print axioms JsProof.Test262.SmTypedEntry.failClosed
#print axioms JsProof.Test262.SmTypedEntry.arrayProto
#print axioms JsProof.Test262.SmTypedEntry.arrayIteratorProto
#print axioms JsProof.Test262.SmTypedEntry.iteratorProto
#print axioms JsProof.Test262.SmTypedEntry.iterator
#print axioms JsProof.Test262.SmTypedEntry.literal
#print axioms JsProof.Test262.SmTypedEntry.world
#print axioms JsProof.Test262.SmTypedEntry.cursorLayout
#print axioms JsProof.Test262.SmTypedEntry.beginValues
#print axioms JsProof.Test262.SmTypedEntry.advance
#print axioms JsProof.Test262.SmTypedEntry.call
#print axioms JsProof.Test262.SmTypedEntry.attach
#print axioms JsProof.Test262.SmTypedEntry.put
#print axioms JsProof.Test262.SmTypedEntry.numbers
#print axioms JsProof.Test262.SmTypedEntry.supplied
#print axioms JsProof.Test262.SmTypedEntry.request
#print axioms JsProof.Test262.SmTypedEntry.arguments
#print axioms JsProof.Test262.SmTypedEntry.begin
#print axioms JsProof.Test262.SmTypedEntry.run
#print axioms JsProof.Test262.SmTypedEntry.events
#print axioms JsProof.Test262.SmTypedEntry.routed
#print axioms JsProof.Test262.SmTypedEntry.late
#print axioms JsProof.Test262.SmTypedEntry.reopened
#print axioms JsProof.Test262.SmTypedEntry.from_array
#print axioms JsProof.Test262.SmTypedEntry.Failed
#print axioms JsProof.Test262.SmTypedEntry.numeric
#print axioms JsProof.Test262.SmTypedEntry.failed
#print axioms JsProof.Test262.SmTypedEntry.only
#print axioms JsProof.Test262.SmTypedEntry.lookup
#print axioms JsProof.Test262.SmTypedEntry.enabled
#print axioms JsProof.Test262.SmTypedEntry.args
#print axioms JsProof.Test262.SmTypedEntry.unwrap
#print axioms JsProof.Test262.SmTypedEntry.build
#print axioms JsProof.Test262.SmTypedEntry.delegated
#print axioms JsProof.Test262.SmTypedEntry.native
#print axioms JsProof.Test262.SmTypedEntry.Resume
#print axioms JsProof.Test262.SmTypedEntry.route
#print axioms JsProof.Test262.SmTypedEntry.forwarded
#print axioms JsProof.Test262.SmTypedEntry.Failed.dispatch
#print axioms JsProof.Test262.SmTypedEntry.piece
#print axioms JsProof.Test262.SmTypedEntry.scheme
#print axioms JsProof.Test262.SmTypedEntry.lex
#print axioms JsProof.Test262.SmTypedEntry.Program
#print axioms JsProof.Test262.SmTypedEntry.atom
#print axioms JsProof.Test262.SmTypedEntry.fields
#print axioms JsProof.Test262.SmTypedEntry.parse
#print axioms JsProof.Test262.SmTypedEntry.Both
#print axioms JsProof.Test262.SmTypedEntry.both
#print axioms JsProof.Test262.SmTypedEntry.approved
#print axioms JsProof.Test262.SmTypedEntry.Runs
#print axioms JsProof.Test262.SmTypedEntry.approved_iff
#print axioms JsProof.Test262.SmTypedEntry.Pass
#print axioms JsProof.Test262.SmTypedEntry.verified
#print axioms JsProof.Test262.SmTypedEntry.Pass.replay
