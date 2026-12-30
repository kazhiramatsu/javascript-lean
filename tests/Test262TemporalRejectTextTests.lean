import Test262TemporalRejectText
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRejectText.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const tests=[\"pt3.4m0s\",\"PX1W\",\"P2D2Y\"];for(const input of tests){assert.throws(RangeError,()=>Temporal.Duration.from(input));}" = true := by kernel_rfl
example : accepts "let t1=new Temporal.PlainDateTime(1990,6,9);assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(t1,\"z\"));assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(\"not a date\",t1));" = true := by kernel_rfl
example : accepts "var ones=\"1\".repeat(340);assert.sameValue(Number(ones),Infinity);var time=new Temporal.PlainTime();var str=\"PT\"+ones+\"S\";assert.throws(RangeError,()=>time.add(str));" = true := by kernel_rfl
example : accepts "var inf=\"9\".repeat(845);assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}Y`));assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}M`));assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}W`));assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}D`));assert.throws(RangeError,()=>Temporal.Duration.from(`PT${inf}H`));assert.throws(RangeError,()=>Temporal.Duration.from(`PT${inf}M`));assert.throws(RangeError,()=>Temporal.Duration.from(`PT${inf}S`));" = true := by kernel_rfl
example : accepts "let t1=new Temporal.PlainDateTime(1990,6,9);assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(t1,\"2024-09-07\"));assert.throws(RangeError,()=>Temporal.PlainDateTime.compare(\"not a date\",t1));" = false := by kernel_rfl
example : accepts "const tests=[\"pt3.4m0s\",\"P02W\",\"P2D2Y\"];for(const input of tests){assert.throws(RangeError,()=>Temporal.Duration.from(input));}" = false := by kernel_rfl
example : accepts "var ones=\"1\".repeat(309);assert.sameValue(Number(ones),Infinity);var time=new Temporal.PlainTime();var str=\"PT\"+ones+\"S\";assert.throws(RangeError,()=>time.add(str));" = false := by kernel_rfl
example : accepts "var ones=\"1\".repeat(340);assert.sameValue(Number(ones),0);var time=new Temporal.PlainTime();var str=\"PT\"+ones+\"S\";assert.throws(RangeError,()=>time.add(str));" = false := by kernel_rfl
example : accepts "var ones=\"0\".repeat(340);assert.sameValue(Number(ones),Infinity);var time=new Temporal.PlainTime();var str=\"PT\"+ones+\"S\";assert.throws(RangeError,()=>time.add(str));" = false := by kernel_rfl
example : accepts "var inf=\"9\".repeat(845);assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}Y`));assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}W`));assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}W`));assert.throws(RangeError,()=>Temporal.Duration.from(`P${inf}D`));assert.throws(RangeError,()=>Temporal.Duration.from(`PT${inf}H`));assert.throws(RangeError,()=>Temporal.Duration.from(`PT${inf}M`));assert.throws(RangeError,()=>Temporal.Duration.from(`PT${inf}S`));" = false := by kernel_rfl
example : accepts "const arg=\"12:01:02X\";assert.throws(RangeError,()=>Temporal.PlainTime.from(arg));" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1999,8,10);assert.throws(RangeError,()=>instance.add(\"P4.5M\"));" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1999,8,10);assert.throws(RangeError,()=>instance.add(\"P4M\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT.2H\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"P5M7Y\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"P7.1D\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT1,0M0S\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT1.04000H0M\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT3M3.4S1H\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT44.1234567890S\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"pT3sT4S\"));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT1.0M\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT5.2H\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"p3y1m4wT9h5m1.5s\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"+P2M\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"-pt6,7s\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT0000000000000000000000000000001M\"));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.from(\"PT0.000000001S\"));" = false := by kernel_rfl

end JsProof.Test262.TemporalRejectText.Examples

#print axioms JsProof.Objects.Temporal.RejectText.increasing
#print axioms JsProof.Objects.Temporal.RejectText.complete
#print axioms JsProof.Objects.Temporal.RejectText.sound
#print axioms JsProof.Objects.Temporal.RejectText.duration_iff
#print axioms JsProof.Objects.Temporal.RejectText.magnitude
#print axioms JsProof.Objects.Temporal.RejectText.readDigits
#print axioms JsProof.Objects.Temporal.RejectText.number
#print axioms JsProof.Objects.Temporal.RejectText.infinity
#print axioms JsProof.Objects.Temporal.RejectText.readCoefficient
#print axioms JsProof.Objects.Temporal.RejectText.failStep
#print axioms JsProof.Objects.Temporal.RejectText.leading
#print axioms JsProof.Objects.Temporal.RejectText.long_invalid
#print axioms JsProof.Test262.TemporalRejectText.excluded
#print axioms JsProof.Test262.TemporalRejectText.call
#print axioms JsProof.Test262.TemporalRejectText.calls
#print axioms JsProof.Test262.TemporalRejectText.loop
#print axioms JsProof.Test262.TemporalRejectText.execute


#print axioms JsProof.Test262.TemporalRejectText.verified
#print axioms JsProof.Test262.TemporalRejectText.prove
