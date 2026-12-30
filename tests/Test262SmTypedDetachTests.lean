import Test262SmTypedDetach
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedDetach.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.toSorted());" = some true := by kernel_rfl
example : inspect "var view = new Int32Array([2147483648]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.with(0,0));" = some true := by kernel_rfl
example : inspect "var view = new Int32Array([0,0]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.toReversed());" = some true := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.toSorted(1));" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.with(1,0));" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.toReversed(1));" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.sort());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, ()\n=> view.toSorted());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(wrong.buffer); assert.throws(TypeError, () => view.toSorted());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(RangeError, () => view.toSorted());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHEDBUFFER(view.buffer); assert.throws(TypeError, () => view.toSorted());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, , 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.toSorted());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => other.toSorted());" = none := by kernel_rfl
example : inspect "var Int32Array = new Int32Array([7, 0, 4]); $DETACHBUFFER(Int32Array.buffer); assert.throws(TypeError, () => Int32Array.toSorted());" = none := by kernel_rfl
example : inspect "var view = new Int32Array([7, 0, 4]); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => view.toSorted()); null;" = none := by kernel_rfl

end JsProof.Test262.SmTypedDetach.Tests

#print axioms JsProof.Test262.SmTypedDetach.lex
#print axioms JsProof.Test262.SmTypedDetach.piece
#print axioms JsProof.Test262.SmTypedDetach.scheme
#print axioms JsProof.Test262.SmTypedDetach.Program
#print axioms JsProof.Test262.SmTypedDetach.items
#print axioms JsProof.Test262.SmTypedDetach.invoked
#print axioms JsProof.Test262.SmTypedDetach.parse
#print axioms JsProof.Test262.SmTypedInput.request
#print axioms JsProof.Test262.SmTypedInput.layout
#print axioms JsProof.Test262.SmTypedInput.width
#print axioms JsProof.Test262.SmTypedInput.image_record
#print axioms JsProof.Test262.SmTypedInput.prepare
#print axioms JsProof.Test262.SmTypedInput.Prepared
#print axioms JsProof.Test262.SmTypedInput.prepare_iff
#print axioms JsProof.Test262.SmTypedInput.Prepared.read
#print axioms JsProof.Test262.SmTypedDetach.input
#print axioms JsProof.Test262.SmTypedDetach.approved
#print axioms JsProof.Test262.SmTypedDetach.Runs
#print axioms JsProof.Test262.SmTypedDetach.approved_iff
#print axioms JsProof.Test262.SmTypedDetach.live_then_invalid
#print axioms JsProof.Test262.SmTypedDetach.Pass
#print axioms JsProof.Test262.SmTypedDetach.verified
#print axioms JsProof.Test262.SmTypedDetach.Pass.replay
