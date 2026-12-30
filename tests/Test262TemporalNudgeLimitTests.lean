import Test262TemporalNudgeLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalNudgeLimit.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45_000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = true := by kernel_rfl
example : accepts "var from=new Temporal.PlainYearMonth(1983,7);var to=new Temporal.PlainYearMonth(1986,7);var options={roundingIncrement:45_000_001};assert.throws(RangeError,()=>from.since(to,options));" = true := by kernel_rfl
example : accepts "var from=new Temporal.PlainDateTime(1983,7,2,12,15);var to=new Temporal.PlainDateTime(1986,7,2,12,15);var options={roundingIncrement:45_000_001,smallestUnit:\"month\"};assert.throws(RangeError,()=>from.since(to,options));" = true := by kernel_rfl
example : accepts "var from=new Temporal.PlainYearMonth(1983,7);var to=new Temporal.PlainYearMonth(1986,7);var options={roundingIncrement:45_000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = true := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:1234,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainYearMonth(1983,7);var to=new Temporal.PlainYearMonth(1986,7);var options={roundingIncrement:0};assert.throws(RangeError,()=>from.since(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDateTime(1983,7,2,12,15);var to=new Temporal.PlainDateTime(1986,7,2,12,15);var options={roundingIncrement:4_000_000_000,smallestUnit:\"month\"};assert.throws(RangeError,()=>from.since(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45_000_001,smallestUnit:\"weeks\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainYearMonth(1983,7);var other=new Temporal.PlainYearMonth(1986,7);var options={roundingIncrement:45_000_001};assert.throws(RangeError,()=>from.since(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDateTime(1986,7,17);var options={roundingIncrement:45_000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainYearMonth(1983,7);var to=new Temporal.PlainYearMonth(1983,7);var options={roundingIncrement:45_000_001};assert.throws(RangeError,()=>from.since(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainYearMonth(1983,7);var to=new Temporal.PlainYearMonth(1972,7);var options={roundingIncrement:45_000_001};assert.throws(RangeError,()=>from.since(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,18);var options={roundingIncrement:45_000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45_000_001,smallestUnit:\"months\"};assert.throws(TypeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDateTime(1983,7,2,12,15);var to=new Temporal.PlainDateTime(1986,7,2,12,15);var options={roundingIncrement:45_000_001,smallestUnit:\"month\"};assert.throws(RangeError,()\n=>from.since(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45_000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));bad;" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45__000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:0_000_001,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45_000_001n,smallestUnit:\"months\"};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl
example : accepts "var from=new Temporal.PlainDate(1983,7,17);var to=new Temporal.PlainDate(1986,7,17);var options={roundingIncrement:45_000_001};assert.throws(RangeError,()=>from.until(to,options));" = false := by kernel_rfl

end JsProof.Test262.TemporalNudgeLimit.Examples

#print axioms JsProof.Objects.Temporal.NudgeLimit.total
#print axioms JsProof.Objects.Temporal.NudgeLimit.whole
#print axioms JsProof.Objects.Temporal.NudgeLimit.beyond
#print axioms JsProof.Objects.Temporal.NudgeLimit.failed

#print axioms JsProof.Test262.TemporalNudgeLimit.settings
#print axioms JsProof.Test262.TemporalNudgeLimit.checked
#print axioms JsProof.Test262.TemporalNudgeLimit.access
#print axioms JsProof.Test262.TemporalNudgeLimit.bindings
#print axioms JsProof.Test262.TemporalNudgeLimit.member
#print axioms JsProof.Test262.TemporalNudgeLimit.present
#print axioms JsProof.Test262.TemporalNudgeLimit.invoke
#print axioms JsProof.Test262.TemporalNudgeLimit.verified
#print axioms JsProof.Test262.TemporalNudgeLimit.realized
#print axioms JsProof.Test262.TemporalNudgeLimit.prove
