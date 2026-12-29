import Test262NumberSpelling
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumberSpelling.Tests

open JsProof.Values

def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : fromParts false 1 309 = some .posInfinity := by kernel_rfl
example : fromParts true 1 309 = some .negInfinity := by kernel_rfl
example : fromParts true 0 999999 = some .negZero := by kernel_rfl
example : fromParts true 1 (-345) = some .negZero := by kernel_rfl
example : fromParts false 99999999999999999999 (-345) = some .posZero := by kernel_rfl
example : fromParts false (10^20) 309 = none := by kernel_rfl
example : fromParts false 1 308 = some (.ofBits 0x7fe1ccf385ebc8a0) := by kernel_rfl
example : fromParts false 5 (-324) = some (.ofBits 1) := by kernel_rfl
example : number [0x180e] = some .nan := by kernel_rfl
example : number [0xfeff] = some .posZero := by kernel_rfl
example : number [0x2028,45,48] = some .negZero := by kernel_rfl
example : number [49,50,0x180e] = some .nan := by kernel_rfl
example : number [0x1680,49,50,0xa0] = some (.ofNat 12) := by kernel_rfl
example : inspect "assert.sameValue(Number('1e20000'),-0e12345,'bad');" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number(\"20E20000\"),20e20000);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Number('-1e-4000'),-0);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Number('\\u180E'),NaN,'x'+(Number('z')));" = some true := by kernel_rfl
example : inspect "function dynaString(s1,s2){return String(s1)+String(s2);}\nassert.sameValue(+(dynaString('  25','0\\u3000')),250);" = some true := by kernel_rfl
example : inspect "function dynaString(s1,s2){return String(s1)+String(s2);}\nassert.sameValue(Number(dynaString('-123.','456E92')),-123.456e92);" = some true := by kernel_rfl
example : inspect "function dynaString(s1,s2){return String(s1)+String(s2);}\nassert.sameValue(Number(dynaString('In','finity')),Number('10e100000'));" = some true := by kernel_rfl
example : inspect "assert.sameValue(Number('-0'),0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number('x'),NaN,'x'+(Number('7')));" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number(\"20E20000\"),20e);" = none := by kernel_rfl
example : inspect "assert.sameValue(Number(\"20E20000\"),20e20000x);" = none := by kernel_rfl
example : inspect "assert.sameValue(Number(\"20E20000\"),020e20000);" = none := by kernel_rfl
example : inspect "function dynaString(s1,s2){return\nString(s1)+String(s2);}\nassert.sameValue(+(dynaString('  25','0\\u3000')),250);" = none := by kernel_rfl
example : inspect "function dynaString(s1,s2){return /*\n*/ String(s1)+String(s2);}\nassert.sameValue(+(dynaString('  25','0\\u3000')),250);" = none := by kernel_rfl
example : inspect "function dynaString(s1,s2){return String(s2)+String(s2);}\nassert.sameValue(+(dynaString('  25','0\\u3000')),250);" = none := by kernel_rfl
example : inspect "function dynaString(s1,s2){return String(s1)+String(s2);}\nassert.sameValue(+(dynaString('  25','0\\u3000')),250); extra();" = none := by kernel_rfl
example : inspect "assert.sameValue(Number('\\u180E'),NaN,'x'+bad(Number('z')));" = none := by kernel_rfl
example : inspect "assert.sameValue(+(dynaString('  25','0\\u3000')),250);" = some false := by kernel_rfl


end JsProof.Test262.NumberSpelling.Tests

#print axioms JsProof.Test262.NumberSpelling.exceptional
#print axioms JsProof.Test262.NumberSpelling.reaches
#print axioms JsProof.Test262.NumberSpelling.overflow
#print axioms JsProof.Test262.NumberSpelling.sub_point
#print axioms JsProof.Test262.NumberSpelling.nearest_zero
#print axioms JsProof.Test262.NumberSpelling.underflow
#print axioms JsProof.Test262.NumberSpelling.direct
#print axioms JsProof.Test262.NumberSpelling.round
#print axioms JsProof.Test262.NumberSpelling.direct_rounded
#print axioms JsProof.Test262.NumberSpelling.round_correct
#print axioms JsProof.Test262.NumberSpelling.fromParts
#print axioms JsProof.Test262.NumberSpelling.fromParts_iff
#print axioms JsProof.Test262.NumberSpelling.extends_old
#print axioms JsProof.Test262.NumberSpelling.evaluate
#print axioms JsProof.Test262.NumberSpelling.Value
#print axioms JsProof.Test262.NumberSpelling.number
#print axioms JsProof.Test262.NumberSpelling.Converts
#print axioms JsProof.Test262.NumberSpelling.evaluate_iff
#print axioms JsProof.Test262.NumberSpelling.number_iff
#print axioms JsProof.Test262.NumberSpelling.preserves
#print axioms JsProof.Test262.NumberSpelling.Converts.unique
#print axioms JsProof.Test262.NumberSpelling.codec
#print axioms JsProof.Test262.NumberSpelling.to_number
#print axioms JsProof.Test262.NumberSpelling.text_identity
#print axioms JsProof.Test262.NumberSpelling.Argument
#print axioms JsProof.Test262.NumberSpelling.Argument.spell
#print axioms JsProof.Test262.NumberSpelling.Spelled
#print axioms JsProof.Test262.NumberSpelling.spell_iff
#print axioms JsProof.Test262.NumberSpelling.Form
#print axioms JsProof.Test262.NumberSpelling.Invocation
#print axioms JsProof.Test262.NumberSpelling.Invocation.result
#print axioms JsProof.Test262.NumberSpelling.Entered
#print axioms JsProof.Test262.NumberSpelling.Entered.frame
#print axioms JsProof.Test262.NumberSpelling.Applied
#print axioms JsProof.Test262.NumberSpelling.applied_iff
#print axioms JsProof.Test262.NumberSpelling.Expected
#print axioms JsProof.Test262.NumberSpelling.Expected.result
#print axioms JsProof.Test262.NumberSpelling.Expects
#print axioms JsProof.Test262.NumberSpelling.expected_iff
#print axioms JsProof.Test262.NumberSpelling.nanText
#print axioms JsProof.Test262.NumberSpelling.nan_text
#print axioms JsProof.Test262.NumberSpelling.Message
#print axioms JsProof.Test262.NumberSpelling.Message.valid
#print axioms JsProof.Test262.NumberSpelling.Finished
#print axioms JsProof.Test262.NumberSpelling.message_iff
#print axioms JsProof.Test262.NumberSpelling.Check
#print axioms JsProof.Test262.NumberSpelling.Check.passes
#print axioms JsProof.Test262.NumberSpelling.Observed
#print axioms JsProof.Test262.NumberSpelling.observed_iff
#print axioms JsProof.Test262.NumberSpelling.Observed.output
#print axioms JsProof.Test262.NumberSpelling.Program
#print axioms JsProof.Test262.NumberSpelling.approved
#print axioms JsProof.Test262.NumberSpelling.Runs
#print axioms JsProof.Test262.NumberSpelling.approved_iff
#print axioms JsProof.Test262.NumberSpelling.Item
#print axioms JsProof.Test262.NumberSpelling.Tokens
#print axioms JsProof.Test262.NumberSpelling.Parser
#print axioms JsProof.Test262.NumberSpelling.numeral
#print axioms JsProof.Test262.NumberSpelling.scan
#print axioms JsProof.Test262.NumberSpelling.lex
#print axioms JsProof.Test262.NumberSpelling.take
#print axioms JsProof.Test262.NumberSpelling.helper
#print axioms JsProof.Test262.NumberSpelling.argument
#print axioms JsProof.Test262.NumberSpelling.invoke
#print axioms JsProof.Test262.NumberSpelling.signed
#print axioms JsProof.Test262.NumberSpelling.expected
#print axioms JsProof.Test262.NumberSpelling.message
#print axioms JsProof.Test262.NumberSpelling.check
#print axioms JsProof.Test262.NumberSpelling.checks
#print axioms JsProof.Test262.NumberSpelling.parse
#print axioms JsProof.Test262.NumberSpelling.Pass
#print axioms JsProof.Test262.NumberSpelling.verified
#print axioms JsProof.Test262.NumberSpelling.Pass.replay
#print axioms JsProof.Test262.NumberSpelling.Pass.values
