import Test262TemporalNewRequired
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalNewRequired.Examples
open Objects.Temporal NewRequired

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "assert.throws(TypeError,()=>Temporal.PlainDate(2027,1,1));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainTime(3,2,1));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainDateTime(2000,7,8,10));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainYearMonth(1973,4));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainMonthDay(9,30));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.ZonedDateTime(16n,'UTC'));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.Duration(1));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.Instant(91n));" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>new Temporal.Instant(1n));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate(2027,1,1));" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()\n=>Temporal.PlainDateTime(2000,7,8,10));" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.ZonedDateTime(16n,'UTC'));after();" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.Now(3,2,1));" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainYearMonth(bad(),4));" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainDate(9007199254740993,1,1));" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Duration(1));" = false := by kernel_rfl

end JsProof.Test262.TemporalNewRequired.Examples

#print axioms JsProof.Objects.Temporal.NewRequired.stops_iff
#print axioms JsProof.Objects.Temporal.NewRequired.rejected
#print axioms JsProof.Objects.Temporal.NewRequired.constructs
#print axioms JsProof.Test262.TemporalNewRequired.verified
#print axioms JsProof.Test262.TemporalNewRequired.possible
#print axioms JsProof.Test262.TemporalNewRequired.realized
#print axioms JsProof.Test262.TemporalNewRequired.prove
