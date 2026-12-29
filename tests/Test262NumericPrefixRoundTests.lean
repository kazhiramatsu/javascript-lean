import Test262NumericPrefix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericPrefix.RoundTests

open JsProof.Values JsProof.Objects





open DecimalToken

example : read 0 = some .posZero := by kernel_rfl
example : read (2^68) = some (.ofNat (2^68)) := by kernel_rfl
example : read (2^72) = some (.ofNat (2^72)) := by kernel_rfl
example : read (2^76) = some (.ofNat (2^76)) := by kernel_rfl
example : read (10^23) = none := by kernel_rfl
example : read (10^22) = some (.ofNat (10^22)) := by kernel_rfl
-- A binary midpoint crossed by the two allowed decimal choices.
def midpoint := 2^70 + 2^17
example : read midpoint = none := by kernel_rfl
example : Decimal.ofRatio false (lower midpoint 100) 1 = some (.ofNat (2^70)) := by kernel_rfl
example : Decimal.ofRatio false (lower midpoint 100 + 100) 1 =
    some (.ofNat (2^70+2^18)) := by kernel_rfl

def check (s : String) := ((lex s).toOption.bind parse).map approved
example : check "assert.sameValue(parseInt('0X010000000000000000000',16),75557863725914323419136);" =
    some true := by kernel_rfl
example : check "assert.sameValue(parseInt('0X010000000000000000000',16),75557863725914320000000);" =
    some true := by kernel_rfl
example : check "assert.sameValue(parseInt('0X010000000000000000000',16),75557863725914310000000);" =
    some false := by kernel_rfl
example : check "assert.sameValue(parseInt('1'),1180591620717411434496);" = none := by kernel_rfl
example : check "assert.sameValue(parseInt('-00',10),-0);" = some true := by kernel_rfl
example : check "assert.sameValue(parseInt('010',8),8);" = some true := by kernel_rfl
example : check "assert.sameValue(parseInt('-10',5),-5);" = some false := by kernel_rfl

end JsProof.Test262.NumericPrefix.RoundTests

#print axioms JsProof.Test262.NumericPrefix.DecimalToken.factor
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.Width
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.width
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.lower
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.Candidate
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.Universal
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.agrees
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.universal_iff
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.read
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.read_iff
#print axioms JsProof.Test262.NumericPrefix.DecimalToken.stable
