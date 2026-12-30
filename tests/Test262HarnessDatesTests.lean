import Test262HarnessDates
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessDates.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(date_1969_end,-1);assert.sameValue(date_2000_start,946684800000);" = some true := by kernel_rfl
example : inspect "assert.sameValue(date_1999_end,-1);assert.sameValue(date_2000_start,946684800000);" = some false := by kernel_rfl
example : inspect "assert.sameValue(date_1969_end,-0);assert.sameValue(date_2000_start,946684800000);" = none := by kernel_rfl
example : inspect "assert.sameValue(date_1969_end,-1);assert.sameValue(date_2000_start,946684800001);" = some false := by kernel_rfl
example : inspect "assert.sameValue(date_1969_end,-1);assert.sameValue(other_2000_start,946684800000);" = some false := by kernel_rfl
example : inspect "" = some false := by kernel_rfl
example : inspect "assert.sameValue(start_of_time,-8640000000000000);" = some true := by kernel_rfl

end JsProof.Test262.HarnessDates.Tests

#print axioms JsProof.Test262.HarnessDates.lex
#print axioms JsProof.Test262.HarnessDates.Program
#print axioms JsProof.Test262.HarnessDates.integer
#print axioms JsProof.Test262.HarnessDates.assertions
#print axioms JsProof.Test262.HarnessDates.parse
#print axioms JsProof.Test262.HarnessDates.agrees
#print axioms JsProof.Test262.HarnessDates.approved
#print axioms JsProof.Test262.HarnessDates.Sequence
#print axioms JsProof.Test262.HarnessDates.sequence
#print axioms JsProof.Test262.HarnessDates.Pass
#print axioms JsProof.Test262.HarnessDates.verified
