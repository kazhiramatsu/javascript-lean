import Test262SmClassLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassLoop.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : approved ⟨.object,2^53,.result⟩ = true := by kernel_rfl
example : approved ⟨.object,2^53+1,.result⟩ = false := by kernel_rfl
example : inspect "class foo extends null{constructor(){this;throw new Test262Error(\"sentinel\");}}for(let i=0;i<1100;i++)assert.throws(ReferenceError,()=>new foo());" = some true := by kernel_rfl
example : inspect "class foo extends null{constructor(){return {};}}for(let i=0;i<3;i++)new foo();" = some true := by kernel_rfl
example : inspect "class foo extends null{constructor(){return undefined;}}for(let i=0;i<4;i++)assert.throws(ReferenceError,()=>new foo());" = some true := by kernel_rfl
example : inspect "class foo extends null{constructor(){return null;}}for(let i=0;i<4;i++)assert.throws(TypeError,()=>new foo());" = some true := by kernel_rfl
example : inspect "class foo extends null{constructor(){}}for(let i=0;i<4;i++)assert.throws(ReferenceError,()=>new foo());" = some true := by kernel_rfl
example : inspect "class foo extends null{constructor(){}}function intermediate(){new foo();}for(let i=0;i<3;i++)assert.throws(ReferenceError,intermediate);" = some true := by kernel_rfl
example : inspect "class foo extends null{constructor(){return\nnull;}}for(let i=0;i<4;i++)assert.throws(TypeError,()=>new foo());" = none := by kernel_rfl
example : inspect "class foo extends null{constructor(){return null;}}for(let i=0;i<4;i++)assert.throws(ReferenceError,()=>new foo());" = some false := by kernel_rfl
example : inspect "class foo extends null{constructor(){return {};}}for(let i=0;i<4;i++)assert.throws(ReferenceError,()=>new foo());" = some false := by kernel_rfl
example : inspect "class foo extends null{constructor(){}}for(let i=0;i<4;i++)assert.throws(TypeError,()=>new foo());" = some false := by kernel_rfl
example : inspect "class foo extends null{constructor(){}}for(let i=0;i<4;i++)new foo();" = some false := by kernel_rfl
example : inspect "class foo extends null{constructor(){}}for(let i=0;i<0;i++)assert.throws(ReferenceError,()=>new foo());" = some false := by kernel_rfl
example : inspect "class foo extends null{constructor(){this;throw\nnew Test262Error(\"sentinel\");}}for(let i=0;i<1100;i++)assert.throws(ReferenceError,()=>new foo());" = none := by kernel_rfl
example : inspect "class foo extends null{constructor(){this;throw new Test262Error(\"sentinel\");}}for(let i=0;i<1100;i\n++)assert.throws(ReferenceError,()=>new foo());" = none := by kernel_rfl
example : inspect "class foo extends null{constructor(){this;throw new Test262Error(\"sentinel\");}}for(let i=0;i<1100;i++)assert.throws(ReferenceError,()\n=>new foo());" = none := by kernel_rfl
example : inspect "class foo extends null{constructor(){this;throw new Test262Error(\"sentinel\");}}for(let i=0;i<1100;i++)assert.throws(ReferenceError,()=>new Foo());" = none := by kernel_rfl
example : inspect "class foo extends Object{constructor(){this;throw new Test262Error(\"sentinel\");}}for(let i=0;i<1100;i++)assert.throws(ReferenceError,()=>new foo());" = none := by kernel_rfl
example : inspect "class foo extends null{constructor(){this;throw new Test262Error(\"sentinel\");}}for(let i=0;i<1100;i++)assert.throws(ReferenceError,()=>new foo());x;" = none := by kernel_rfl

end JsProof.Test262.SmClassLoop.Tests

#print axioms JsProof.Test262.SmIntrinsicError.Kind
#print axioms JsProof.Test262.SmIntrinsicError.Kind.ctor
#print axioms JsProof.Test262.SmIntrinsicError.Kind.object
#print axioms JsProof.Test262.SmIntrinsicError.Ready
#print axioms JsProof.Test262.SmIntrinsicError.initial
#print axioms JsProof.Test262.SmIntrinsicError.next
#print axioms JsProof.Test262.SmIntrinsicError.raise
#print axioms JsProof.Test262.SmIntrinsicError.Ready.after
#print axioms JsProof.Test262.SmIntrinsicError.prototype
#print axioms JsProof.Test262.SmIntrinsicError.Constructor
#print axioms JsProof.Test262.SmIntrinsicError.lookup
#print axioms JsProof.Test262.SmIntrinsicError.Checked
#print axioms JsProof.Test262.SmIntrinsicError.Ready.checked
#print axioms JsProof.Test262.SmIntrinsicError.Checked.effects
#print axioms JsProof.Test262.SmClassLoop.lex
#print axioms JsProof.Test262.SmClassLoop.scheme
#print axioms JsProof.Test262.SmClassLoop.piece
#print axioms JsProof.Test262.SmClassLoop.Body
#print axioms JsProof.Test262.SmClassLoop.Via
#print axioms JsProof.Test262.SmClassLoop.Expect
#print axioms JsProof.Test262.SmClassLoop.Program
#print axioms JsProof.Test262.SmClassLoop.body
#print axioms JsProof.Test262.SmClassLoop.error
#print axioms JsProof.Test262.SmClassLoop.make
#print axioms JsProof.Test262.SmClassLoop.loopBody
#print axioms JsProof.Test262.SmClassLoop.parse
#print axioms JsProof.Test262.SmClassLoop.initial
#print axioms JsProof.Test262.SmClassLoop.installed
#print axioms JsProof.Test262.SmClassLoop.code
#print axioms JsProof.Test262.SmClassLoop.definition
#print axioms JsProof.Test262.SmClassLoop.plain
#print axioms JsProof.Test262.SmClassLoop.after
#print axioms JsProof.Test262.SmClassLoop.completion
#print axioms JsProof.Test262.SmClassLoop.answer
#print axioms JsProof.Test262.SmClassLoop.machine
#print axioms JsProof.Test262.SmClassLoop.Body.allocations
#print axioms JsProof.Test262.SmClassLoop.Ran
#print axioms JsProof.Test262.SmClassLoop.ran
#print axioms JsProof.Test262.SmClassLoop.errorOf
#print axioms JsProof.Test262.SmClassLoop.classify
#print axioms JsProof.Test262.SmClassLoop.classified
#print axioms JsProof.Test262.SmClassLoop.Expect.error
#print axioms JsProof.Test262.SmClassLoop.Callee
#print axioms JsProof.Test262.SmClassLoop.supplied
#print axioms JsProof.Test262.SmClassLoop.allocations
#print axioms JsProof.Test262.SmClassLoop.Snapshot
#print axioms JsProof.Test262.SmClassLoop.beginLoop
#print axioms JsProof.Test262.SmClassLoop.Snapshot.Valid
#print axioms JsProof.Test262.SmClassLoop.valid
#print axioms JsProof.Test262.SmClassLoop.Snapshot.next
#print axioms JsProof.Test262.SmClassLoop.Snapshot.Valid.next
#print axioms JsProof.Test262.SmClassLoop.Delivered
#print axioms JsProof.Test262.SmClassLoop.Step
#print axioms JsProof.Test262.SmClassLoop.step
#print axioms JsProof.Test262.SmClassLoop.Step.exact
#print axioms JsProof.Test262.SmClassLoop.Advance
#print axioms JsProof.Test262.SmClassLoop.advance
#print axioms JsProof.Test262.SmClassLoop.Steps
#print axioms JsProof.Test262.SmClassLoop.repeated
#print axioms JsProof.Test262.SmClassLoop.Steps.post
#print axioms JsProof.Test262.SmClassLoop.Steps.count
#print axioms JsProof.Test262.SmClassLoop.Final
#print axioms JsProof.Test262.SmClassLoop.lastStep
#print axioms JsProof.Test262.SmClassLoop.Steps.last
#print axioms JsProof.Test262.SmClassLoop.approved
#print axioms JsProof.Test262.SmClassLoop.Runs
#print axioms JsProof.Test262.SmClassLoop.approved_iff
#print axioms JsProof.Test262.SmClassLoop.Pass
#print axioms JsProof.Test262.SmClassLoop.verified
#print axioms JsProof.Test262.SmClassLoop.Pass.replay
