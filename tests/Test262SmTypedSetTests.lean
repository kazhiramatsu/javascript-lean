import Test262SmTypedSet
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedSet.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : Program.needsDetach (.detach 0 []) = true := by kernel_rfl
example : Program.needsDetach (.negativeOffset 7) = false := by kernel_rfl
example : negative Number.negInfinity = true := by kernel_rfl
example : negative Number.nan = false := by kernel_rfl
example : negative Number.negZero = false := by kernel_rfl
example : negative Number.posInfinity = false := by kernel_rfl

example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = some true := by kernel_rfl
example : inspect "/* synthetic zero-size target */ assert.throws(RangeError,function(){ new Uint8Array().set([], -6); });" = some true := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"0xff\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = some false := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \" \";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = some false := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"not-a-digit\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = some true := by kernel_rfl
example : inspect "let ta=new BigInt64Array(0); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = some false := by kernel_rfl
example : inspect "/* synthetic zero-size target */ assert.throws(RangeError,function(){ new Uint8Array().set([], -0); });" = some false := by kernel_rfl
example : inspect "/* synthetic zero-size target */ assert.throws(SyntaxError,function(){ new Uint8Array().set([], -6); });" = none := by kernel_rfl
example : inspect "/* synthetic zero-size target */ assert.throws(RangeError,function(){ new Uint8Array().set([1], -6); });" = none := by kernel_rfl
example : inspect "let ta=new BigUint64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = none := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return\n1;},0:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = none := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},1:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = none := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return\n\"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = none := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(obj.buffer);return 1;},0:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj));" = none := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"7x\";}},}; assert.throws(RangeError,()=>ta.set(obj));" = none := by kernel_rfl
example : inspect "let ta=new BigInt64Array(3); let obj={get length(){$DETACHBUFFER(ta.buffer);return 1;},0:{valueOf(){return \"7x\";}},}; assert.throws(SyntaxError,()=>ta.set(obj,0));" = none := by kernel_rfl

end JsProof.Test262.SmTypedSet.Tests

#print axioms JsProof.Test262.SmTypedSet.config
#print axioms JsProof.Test262.SmTypedSet.bytesOf
#print axioms JsProof.Test262.SmTypedSet.live
#print axioms JsProof.Test262.SmTypedSet.Built
#print axioms JsProof.Test262.SmTypedSet.built
#print axioms JsProof.Test262.SmTypedSet.Mark
#print axioms JsProof.Test262.SmTypedSet.State
#print axioms JsProof.Test262.SmTypedSet.Memory
#print axioms JsProof.Test262.SmTypedSet.input
#print axioms JsProof.Test262.SmTypedSet.holder
#print axioms JsProof.Test262.SmTypedSet.base
#print axioms JsProof.Test262.SmTypedSet.ready
#print axioms JsProof.Test262.SmTypedSet.before
#print axioms JsProof.Test262.SmTypedSet.after
#print axioms JsProof.Test262.SmTypedSet.converted
#print axioms JsProof.Test262.SmTypedSet.failed
#print axioms JsProof.Test262.SmTypedSet.access
#print axioms JsProof.Test262.SmTypedSet.conversion
#print axioms JsProof.Test262.SmTypedSet.put
#print axioms JsProof.Test262.SmTypedSet.operations
#print axioms JsProof.Test262.SmTypedSet.stable
#print axioms JsProof.Test262.SmTypedSet.primary
#print axioms JsProof.Test262.SmTypedSet.machine
#print axioms JsProof.Test262.SmTypedSet.inspected
#print axioms JsProof.Test262.SmTypedSet.removed
#print axioms JsProof.Test262.SmTypedSet.Invalid
#print axioms JsProof.Test262.SmTypedSet.invalid
#print axioms JsProof.Test262.SmTypedSet.invalid_iff
#print axioms JsProof.Test262.SmTypedSet.Captured
#print axioms JsProof.Test262.SmTypedSet.expected
#print axioms JsProof.Test262.SmTypedSet.ErrorPath
#print axioms JsProof.Test262.SmTypedSet.rejected
#print axioms JsProof.Test262.SmTypedSet.executes
#print axioms JsProof.Test262.SmTypedSet.error_path
#print axioms JsProof.Test262.SmTypedSet.ErrorPath.only
#print axioms JsProof.Test262.SmTypedSet.negative
#print axioms JsProof.Test262.SmTypedSet.range_iff
#print axioms JsProof.Test262.SmTypedSet.short
#print axioms JsProof.Test262.SmTypedSet.ordinary
#print axioms JsProof.Test262.SmTypedSet.minimal
#print axioms JsProof.Test262.SmTypedSet.zero
#print axioms JsProof.Test262.SmTypedSet.attempt
#print axioms JsProof.Test262.SmTypedSet.project
#print axioms JsProof.Test262.SmTypedSet.Cut
#print axioms JsProof.Test262.SmTypedSet.cut_iff
#print axioms JsProof.Test262.SmTypedSet.Cut.only
#print axioms JsProof.Test262.SmTypedSet.lex
#print axioms JsProof.Test262.SmTypedSet.Program
#print axioms JsProof.Test262.SmTypedSet.Program.needsDetach
#print axioms JsProof.Test262.SmTypedSet.parse
#print axioms JsProof.Test262.SmTypedSet.approved
#print axioms JsProof.Test262.SmTypedSet.Runs
#print axioms JsProof.Test262.SmTypedSet.approved_iff
#print axioms JsProof.Test262.SmTypedSet.Pass
#print axioms JsProof.Test262.SmTypedSet.verified
#print axioms JsProof.Test262.SmTypedSet.Pass.replay
