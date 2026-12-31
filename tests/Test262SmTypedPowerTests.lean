import Test262SmTypedPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedPower.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : reason .int16 false 2147483647 = .misaligned := by kernel_rfl
example : reason .int16 false 2147483648 = .offsetRange := by kernel_rfl
example : reason .float64 true 4294967297 = .capacity := by kernel_rfl
example : leading.index .int32 = 2147483644 := by kernel_rfl
example : leading.eval .int8 displaced = some (.ofNat 0) := by kernel_rfl
example : (JsProof.Objects.TypedArrays.Region.run (input .int8 false (.ofNat 0))
    TypedArrayStates.targetId block).1 = .ok empty := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);\nfor(let TA of typedArrayConstructors) {\n assert.throws(RangeError,()=>new TA(ab,2 ** 31-TA.BYTES_PER_ELEMENT));\n assert.throws(RangeError,()=>new TA(ab,0,2 ** 32-1));\n assert.throws(RangeError,()=>new TA(ab,2**32+TA.BYTES_PER_ELEMENT));\n assert.throws(RangeError,()=>new TA(ab,0,2**31+1));\n}" = some true := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);\nfor(let TA of typedArrayConstructors) {\n assert.throws(RangeError,()=>new TA(ab,2**32-TA.BYTES_PER_ELEMENT));\n}" = some false := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);\nfor(let TA of typedArrayConstructors) {\n assert.throws(RangeError,()=>new TA(ab,2* *31-TA.BYTES_PER_ELEMENT));\n}" = none := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);\nfor(let TA of typedArrayConstructors) {\n assert.throws(RangeError,()=>new TA(ab,2**=31-TA.BYTES_PER_ELEMENT));\n}" = none := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);\nfor(let TA of typedArrayConstructors) {\n assert.throws(RangeError,()=>new TA(ab,2**30-TA.BYTES_PER_ELEMENT));\n}" = none := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);\nfor(let TA of typedArrayConstructors) {\n assert.throws(TypeError,()=>new TA(ab,2**31-TA.BYTES_PER_ELEMENT));\n}" = none := by kernel_rfl
example : inspect "const ab=new ArrayBuffer(0);for(let TA of typedArrayConstructors){}" = some false := by kernel_rfl

end JsProof.Test262.SmTypedPower.Tests

#print axioms JsProof.Test262.SmTypedPower.Exponent
#print axioms JsProof.Test262.SmTypedPower.Exponent.n
#print axioms JsProof.Test262.SmTypedPower.Shift
#print axioms JsProof.Test262.SmTypedPower.Probe
#print axioms JsProof.Test262.SmTypedPower.meaning
#print axioms JsProof.Test262.SmTypedPower.raw
#print axioms JsProof.Test262.SmTypedPower.Exact
#print axioms JsProof.Test262.SmTypedPower.inputs
#print axioms JsProof.Test262.SmTypedPower.exponent
#print axioms JsProof.Test262.SmTypedPower.shifted
#print axioms JsProof.Test262.SmTypedPower.translated
#print axioms JsProof.Test262.SmTypedPower.Probe.index
#print axioms JsProof.Test262.SmTypedPower.Probe.eval
#print axioms JsProof.Test262.SmTypedPower.widths
#print axioms JsProof.Test262.SmTypedPower.bounded
#print axioms JsProof.Test262.SmTypedPower.rounded
#print axioms JsProof.Test262.SmTypedPower.calculated
#print axioms JsProof.Test262.SmTypedPower.block
#print axioms JsProof.Test262.SmTypedPower.observed
#print axioms JsProof.Test262.SmTypedPower.measured
#print axioms JsProof.Test262.SmTypedPower.input
#print axioms JsProof.Test262.SmTypedPower.reason
#print axioms JsProof.Test262.SmTypedPower.reason_range
#print axioms JsProof.Test262.SmTypedPower.out_of_bounds
#print axioms JsProof.Test262.SmTypedPower.Rejected
#print axioms JsProof.Test262.SmTypedPower.rejected
#print axioms JsProof.Test262.SmTypedPower.fixed_reason
#print axioms JsProof.Test262.SmTypedPower.displaced
#print axioms JsProof.Test262.SmTypedPower.leading
#print axioms JsProof.Test262.SmTypedPower.empty
#print axioms JsProof.Test262.SmTypedPower.shift_zero
#print axioms JsProof.Test262.SmTypedPower.live_zero
#print axioms JsProof.Test262.SmTypedPower.counterexample
#print axioms JsProof.Test262.SmTypedPower.Raised
#print axioms JsProof.Test262.SmTypedPower.Row
#print axioms JsProof.Test262.SmTypedPower.Observed
#print axioms JsProof.Test262.SmTypedPower.Behavior
#print axioms JsProof.Test262.SmTypedPower.series
#print axioms JsProof.Test262.SmTypedPower.all
#print axioms JsProof.Test262.SmTypedPower.visits
#print axioms JsProof.Test262.SmTypedPower.Observed.count
#print axioms JsProof.Test262.SmTypedPower.Observed.each
#print axioms JsProof.Test262.SmTypedPower.fails
#print axioms JsProof.Test262.SmTypedPower.witnessed
#print axioms JsProof.Test262.SmTypedPower.piece
#print axioms JsProof.Test262.SmTypedPower.scheme
#print axioms JsProof.Test262.SmTypedPower.lex
#print axioms JsProof.Test262.SmTypedPower.Program
#print axioms JsProof.Test262.SmTypedPower.suffix
#print axioms JsProof.Test262.SmTypedPower.shift
#print axioms JsProof.Test262.SmTypedPower.power
#print axioms JsProof.Test262.SmTypedPower.probe
#print axioms JsProof.Test262.SmTypedPower.list
#print axioms JsProof.Test262.SmTypedPower.parse
#print axioms JsProof.Test262.SmTypedPower.approved
#print axioms JsProof.Test262.SmTypedPower.Runs
#print axioms JsProof.Test262.SmTypedPower.approved_iff
#print axioms JsProof.Test262.SmTypedPower.Pass
#print axioms JsProof.Test262.SmTypedPower.verified
#print axioms JsProof.Test262.SmTypedPower.Pass.replay
