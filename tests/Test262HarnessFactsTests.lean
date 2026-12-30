import Test262HarnessFacts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessFacts.Tests

open JsProof.Values


def inspect (mode : Helper) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect .hex "assert.sameValue(decimalToHexString(-2),'FFFFFFFE');\nassert.sameValue(decimalToPercentHexString(-2),'%FE');\nassert.sameValue(decimalToHexString(0.8),'0000');\nassert.sameValue(decimalToPercentHexString(0.8),'%00');\nassert.sameValue(decimalToHexString(4097),'1001');\nassert.sameValue(decimalToPercentHexString(4097),'%01');" = some true := by kernel_rfl
example : inspect .hex "assert.sameValue(decimalToHexString(-2),'FFFFFFFE');\nassert.sameValue(decimalToPercentHexString(-2),'%FF');\nassert.sameValue(decimalToHexString(0.8),'0000');\nassert.sameValue(decimalToPercentHexString(0.8),'%00');\nassert.sameValue(decimalToHexString(4097),'1001');\nassert.sameValue(decimalToPercentHexString(4097),'%01');" = some false := by kernel_rfl
example : inspect .hex "assert.sameValue(decimalToHexString(-2),'FFFFfffe');\nassert.sameValue(decimalToPercentHexString(-2),'%FE');\nassert.sameValue(decimalToHexString(0.8),'0000');\nassert.sameValue(decimalToPercentHexString(0.8),'%00');\nassert.sameValue(decimalToHexString(4097),'1001');\nassert.sameValue(decimalToPercentHexString(4097),'%01');" = some false := by kernel_rfl
example : inspect .nans "for(var i=0;i<NaNs.length;i++){assert.sameValue(Number.isNaN(NaNs[i]),true,\"element \"+i);}" = some true := by kernel_rfl
example : inspect .nans "for(var i=0;i<NaNs.length;i++){assert.sameValue(Number.isNaN(NaNs[i]),false,\"element \"+i);}" = some false := by kernel_rfl
example : inspect .nans "for(var i=0;i<NaNs.length;i\n++){assert.sameValue(Number.isNaN(NaNs[i]),true,\"element \"+i);}" = none := by kernel_rfl
example : inspect .limit "assert.sameValue($MAX_ITERATIONS,100000);" = some true := by kernel_rfl
example : inspect .limit "assert.sameValue($MAX_ITERATIONS,99999);" = some false := by kernel_rfl
example : inspect .locale "assert.sameValue(getLocaleBaseName('es-MX-a-latn-x-a'),'es-MX','first');assert.sameValue(getLocaleBaseName('a-AB-123'),'a-AB-123','first char');" = some true := by kernel_rfl
example : inspect .locale "assert.sameValue(getLocaleBaseName('es-MX-a-latn-x-a'),'es-mx','first');assert.sameValue(getLocaleBaseName('a-AB-123'),'a-AB-123','first char');" = some false := by kernel_rfl
example : inspect .locale "assert.sameValue(getLocaleBaseName('es-MX-aa-latn-x-a'),'es-MX','first');assert.sameValue(getLocaleBaseName('a-AB-123'),'a-AB-123','first char');" = some false := by kernel_rfl
example : inspect .hex "assert.sameValue(getLocaleBaseName('es-MX-a-latn-x-a'),'es-MX','first');assert.sameValue(getLocaleBaseName('a-AB-123'),'a-AB-123','first char');" = some false := by kernel_rfl
example : inspect .limit "for(var i=0;i<NaNs.length;i++){assert.sameValue(Number.isNaN(NaNs[i]),true,\"element \"+i);}" = some false := by kernel_rfl
example : inspect .locale "assert.sameValue(getLocaleBaseName('es-MX-a-latn-x-a'),'es-MX','first');assert.sameValue(getLocaleBaseName('a-AB-123'),'a-AB-123','first char');extra();" = none := by kernel_rfl

end JsProof.Test262.HarnessFacts.Tests

#print axioms JsProof.Test262.HarnessFacts.Hex.test
#print axioms JsProof.Test262.HarnessFacts.Hex.tested
#print axioms JsProof.Test262.HarnessFacts.Hex.digits
#print axioms JsProof.Test262.HarnessFacts.Hex.Written
#print axioms JsProof.Test262.HarnessFacts.Hex.written
#print axioms JsProof.Test262.HarnessFacts.Hex.padded
#print axioms JsProof.Test262.HarnessFacts.Hex.minimum
#print axioms JsProof.Test262.HarnessFacts.Hex.full
#print axioms JsProof.Test262.HarnessFacts.Hex.rendered
#print axioms JsProof.Test262.HarnessFacts.Hex.percent
#print axioms JsProof.Test262.HarnessFacts.Hex.percent_byte
#print axioms JsProof.Test262.HarnessFacts.Locale.scan
#print axioms JsProof.Test262.HarnessFacts.Locale.Prefix
#print axioms JsProof.Test262.HarnessFacts.Locale.prefix_iff
#print axioms JsProof.Test262.HarnessFacts.Locale.base
#print axioms JsProof.Test262.HarnessFacts.Locale.Returns
#print axioms JsProof.Test262.HarnessFacts.Locale.base_iff
#print axioms JsProof.Test262.HarnessFacts.lex
#print axioms JsProof.Test262.HarnessFacts.Helper
#print axioms JsProof.Test262.HarnessFacts.Argument
#print axioms JsProof.Test262.HarnessFacts.Argument.answer
#print axioms JsProof.Test262.HarnessFacts.Program
#print axioms JsProof.Test262.HarnessFacts.Program.helper
#print axioms JsProof.Test262.HarnessFacts.Tested
#print axioms JsProof.Test262.HarnessFacts.validate
#print axioms JsProof.Test262.HarnessFacts.validate_iff
#print axioms JsProof.Test262.HarnessFacts.Loop
#print axioms JsProof.Test262.HarnessFacts.checked
#print axioms JsProof.Test262.HarnessFacts.Passed
#print axioms JsProof.Test262.HarnessFacts.evaluate
#print axioms JsProof.Test262.HarnessFacts.evaluate_iff
#print axioms JsProof.Test262.HarnessFacts.Runs
#print axioms JsProof.Test262.HarnessFacts.approved
#print axioms JsProof.Test262.HarnessFacts.approved_iff
#print axioms JsProof.Test262.HarnessFacts.Decode.assertion
#print axioms JsProof.Test262.HarnessFacts.Decode.literal
#print axioms JsProof.Test262.HarnessFacts.Decode.signed
#print axioms JsProof.Test262.HarnessFacts.Decode.format
#print axioms JsProof.Test262.HarnessFacts.Decode.locales
#print axioms JsProof.Test262.HarnessFacts.Decode.nanLoop
#print axioms JsProof.Test262.HarnessFacts.parse
#print axioms JsProof.Test262.HarnessFacts.Pass
#print axioms JsProof.Test262.HarnessFacts.verified
#print axioms JsProof.Test262.HarnessFacts.Pass.replay
