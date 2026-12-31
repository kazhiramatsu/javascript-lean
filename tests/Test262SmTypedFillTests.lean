import Test262SmTypedFill
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedFill.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open SmTypedHook
example : (last .early).extra.trace = [.read,.entered,.detach] := by kernel_rfl
example : (last .late).extra.trace = [.entered,.read,.detach] := by kernel_rfl
example : width 0 .detached = none := by kernel_rfl
example : width 0 (.live 0) = some 0 := by kernel_rfl
example : (ops 0 .late 45).check (last .late) = none := by kernel_rfl

example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = some true := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4097]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = some false := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return\n{ valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value,0));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(RangeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return value; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()\n=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl
example : inspect "function DetachArrayBufferValue(buffer,value){\n  return { valueOf(){ $DETACHBUFFER(buffer);return\nvalue; } };\n}\nfunction DetachTypedArrayValue(ta,value){\n  return { valueOf(){ $DETACHBUFFER(ta.buffer);return value; } };\n}\nfor(let length of [0,7]){\n  let ta=new Int32Array(length);\n  let value=DetachArrayBufferValue(ta.buffer,45);\n  assert.throws(TypeError,()=>ta.fill(value));\n}\nfor(let length of [2,0,4096]){\n  let ta=new Int32Array(length);\n  let value=DetachTypedArrayValue(ta,99);\n  assert.throws(TypeError,()=>ta.fill(value));\n}" = none := by kernel_rfl

end JsProof.Test262.SmTypedFill.Tests

#print axioms JsProof.Test262.SmTypedLoop.traversal
#print axioms JsProof.Test262.SmTypedLoop.drain
#print axioms JsProof.Test262.SmTypedLoop.Literal
#print axioms JsProof.Test262.SmTypedLoop.drain_iff
#print axioms JsProof.Test262.SmTypedLoop.Body
#print axioms JsProof.Test262.SmTypedLoop.Visits
#print axioms JsProof.Test262.SmTypedLoop.Loop
#print axioms JsProof.Test262.SmTypedLoop.zip
#print axioms JsProof.Test262.SmTypedLoop.unzip
#print axioms JsProof.Test262.SmTypedLoop.Completed
#print axioms JsProof.Test262.SmTypedLoop.completed_iff
#print axioms JsProof.Test262.SmTypedHook.request
#print axioms JsProof.Test262.SmTypedHook.layout
#print axioms JsProof.Test262.SmTypedHook.bytesOf
#print axioms JsProof.Test262.SmTypedHook.width
#print axioms JsProof.Test262.SmTypedHook.Begun
#print axioms JsProof.Test262.SmTypedHook.begun
#print axioms JsProof.Test262.SmTypedHook.captured
#print axioms JsProof.Test262.SmTypedHook.buffer
#print axioms JsProof.Test262.SmTypedHook.gone
#print axioms JsProof.Test262.SmTypedHook.Lookup
#print axioms JsProof.Test262.SmTypedHook.linked
#print axioms JsProof.Test262.SmTypedHook.Timing
#print axioms JsProof.Test262.SmTypedHook.Mark
#print axioms JsProof.Test262.SmTypedHook.State
#print axioms JsProof.Test262.SmTypedHook.holder
#print axioms JsProof.Test262.SmTypedHook.value
#print axioms JsProof.Test262.SmTypedHook.nodes
#print axioms JsProof.Test262.SmTypedHook.start
#print axioms JsProof.Test262.SmTypedHook.last
#print axioms JsProof.Test262.SmTypedHook.call
#print axioms JsProof.Test262.SmTypedHook.conversion
#print axioms JsProof.Test262.SmTypedHook.scalar
#print axioms JsProof.Test262.SmTypedHook.numeric
#print axioms JsProof.Test262.SmTypedHook.ops
#print axioms JsProof.Test262.SmTypedHook.Detached
#print axioms JsProof.Test262.SmTypedHook.detached
#print axioms JsProof.Test262.SmTypedFill.lex
#print axioms JsProof.Test262.SmTypedFill.piece
#print axioms JsProof.Test262.SmTypedFill.scheme
#print axioms JsProof.Test262.SmTypedFill.Batch
#print axioms JsProof.Test262.SmTypedFill.Program
#print axioms JsProof.Test262.SmTypedFill.name
#print axioms JsProof.Test262.SmTypedFill.method
#print axioms JsProof.Test262.SmTypedFill.batch
#print axioms JsProof.Test262.SmTypedFill.parse
#print axioms JsProof.Test262.SmTypedFill.fill
#print axioms JsProof.Test262.SmTypedFill.query
#print axioms JsProof.Test262.SmTypedFill.Attempt
#print axioms JsProof.Test262.SmTypedFill.attempt
#print axioms JsProof.Test262.SmTypedFill.visits_iff
#print axioms JsProof.Test262.SmTypedFill.visit_count
#print axioms JsProof.Test262.SmTypedFill.Batch.ok
#print axioms JsProof.Test262.SmTypedFill.Batch.Loop
#print axioms JsProof.Test262.SmTypedFill.checked_iff
#print axioms JsProof.Test262.SmTypedFill.approved
#print axioms JsProof.Test262.SmTypedFill.Runs
#print axioms JsProof.Test262.SmTypedFill.approved_iff
#print axioms JsProof.Test262.SmTypedFill.count
#print axioms JsProof.Test262.SmTypedFill.Pass
#print axioms JsProof.Test262.SmTypedFill.verified
#print axioms JsProof.Test262.SmTypedFill.Pass.replay
