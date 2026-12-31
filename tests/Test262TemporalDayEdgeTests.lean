import Test262TemporalDayEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDayEdge.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(8_640_000_000_000_000_000_000n,'UTC');assert.throws(RangeError,()=>zdt.hoursInDay);" = true := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-86_400n*10n**17n,'+00:17');assert.throws(RangeError,()=>zdt.hoursInDay);" = true := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-86_400n*10n**17n,'+00:17');assert.throws(RangeError,()=>zdt.startOfDay());" = true := by kernel_rfl
example : accepts "const z=new Temporal.ZonedDateTime(-8_640_000_000_000_000_000_000n,'UTC');assert(z.startOfDay().equals(z));" = true := by kernel_rfl
example : accepts "const z=new Temporal.ZonedDateTime(0n,'+00');assert(z.startOfDay().equals(z));" = true := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-86_400n*10n**17n,'+00:17');assert.throws(RangeError,()=>zdt.withPlainTime());" = true := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(86_400n*10n**17n,'+02:00');assert.throws(RangeError,()=>zdt.withPlainTime('03:45'));" = true := by kernel_rfl
example : accepts "var roundTo={smallestUnit:'day'};var zdt;zdt=new Temporal.ZonedDateTime(8_640_000_000_000_000_000_000n,'+04');assert.throws(RangeError,()=>zdt.round(roundTo));" = true := by kernel_rfl
example : accepts "var nsMaxInstant=8_640_000_000_000_000_000_000n;var epochNs=nsMaxInstant;var zdt=new Temporal.ZonedDateTime(epochNs,'+23:55');var roundTo={smallestUnit:'minute',roundingMode:'ceil',roundingIncrement:20,};assert.throws(RangeError,()=>zdt.round(roundTo),'upper');" = true := by kernel_rfl
example : accepts "var roundTo={smallestUnit:'day'};var zdt;zdt=new Temporal.ZonedDateTime(-(86_400n*10n**17n),'-01');assert.throws(RangeError,()=>zdt.round(roundTo));" = true := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(0n,'+00:17');assert.throws(RangeError,()=>zdt.hoursInDay);" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(86_400n*10n**17n,'UTC');assert.throws(RangeError,()=>zdt.withPlainTime('00:00'));" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-86_400n*10n**17n,'+00:17');assert.throws(RangeError,()=>zdt.withPlainTime('24:00'));" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-86_400n*10n**17n,'+00:17');assert.throws(RangeError,()=>zdt.round(roundTo));" = false := by kernel_rfl
example : accepts "var roundTo={smallestUnit:'weeks'};var zdt;zdt=new Temporal.ZonedDateTime(8_640_000_000_000_000_000_000n,'UTC');assert.throws(RangeError,()=>zdt.round(roundTo));" = false := by kernel_rfl
example : accepts "const z=new Temporal.ZonedDateTime(1n,'UTC');assert(z.startOfDay().equals(z));" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-1n,'UTC');assert.throws(RangeError,()=>zdt.startOfDay());" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(1n*10n**29n,'+00:17');assert.throws(RangeError,()=>zdt.hoursInDay);" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(86400n*10n* *17n,'+00:17');assert.throws(RangeError,()=>zdt.hoursInDay);" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(1n*-10n**19n,'+00:17');assert.throws(RangeError,()=>zdt.hoursInDay);" = false := by kernel_rfl
example : accepts "var zdt;zdt=new Temporal.ZonedDateTime(-86_400n*10n**17n,'+00:17');assert.throws(RangeError,()\n=>zdt.hoursInDay);" = false := by kernel_rfl
example : accepts "const z=new Temporal.ZonedDateTime(0n,'UTC');assert(z.startOfDay().equals(z));void 1;" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8_640_000_000_000_000_000_000n;var epochNs=nsMaxInstant;var zdt=new Temporal.ZonedDateTime(epochNs,'+00:00');var roundTo={smallestUnit:'minute',roundingMode:'ceil',roundingIncrement:20,};assert.throws(RangeError,()=>zdt.round(roundTo),'upper');" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8_640_000_000_000_000_000_000n;var epochNs=missing;var zdt=new Temporal.ZonedDateTime(epochNs,'+23:44');var roundTo={smallestUnit:'minute',roundingMode:'ceil',roundingIncrement:20,};assert.throws(RangeError,()=>zdt.round(roundTo),'upper');" = false := by kernel_rfl

end JsProof.Test262.TemporalDayEdge.Examples

#print axioms JsProof.Objects.Temporal.DayEdge.located
#print axioms JsProof.Objects.Temporal.DayEdge.accepted
#print axioms JsProof.Objects.Temporal.DayEdge.rejected
#print axioms JsProof.Objects.Temporal.DayEdge.failedDay
#print axioms JsProof.Objects.Temporal.DayEdge.invalidRound
#print axioms JsProof.Objects.Temporal.DayEdge.roundFailure
#print axioms JsProof.Objects.Temporal.DayEdge.timeFailure
#print axioms JsProof.Test262.TemporalDayEdge.evaluated

#print axioms JsProof.Test262.TemporalDayEdge.rounded
#print axioms JsProof.Test262.TemporalDayEdge.result
#print axioms JsProof.Test262.TemporalDayEdge.valid
#print axioms JsProof.Test262.TemporalDayEdge.Home.more
#print axioms JsProof.Test262.TemporalDayEdge.possible
#print axioms JsProof.Test262.TemporalDayEdge.reads
#print axioms JsProof.Test262.TemporalDayEdge.getter
#print axioms JsProof.Test262.TemporalDayEdge.pointValid
#print axioms JsProof.Test262.TemporalDayEdge.entered
#print axioms JsProof.Test262.TemporalDayEdge.retain
#print axioms JsProof.Test262.TemporalDayEdge.prepare
#print axioms JsProof.Test262.TemporalDayEdge.finish
#print axioms JsProof.Test262.TemporalDayEdge.declared
#print axioms JsProof.Test262.TemporalDayEdge.written
#print axioms JsProof.Test262.TemporalDayEdge.saved
#print axioms JsProof.Test262.TemporalDayEdge.construct
#print axioms JsProof.Test262.TemporalDayEdge.runAssertion
#print axioms JsProof.Test262.TemporalDayEdge.steps
#print axioms JsProof.Test262.TemporalDayEdge.start
#print axioms JsProof.Test262.TemporalDayEdge.frame
#print axioms JsProof.Test262.TemporalDayEdge.verified
#print axioms JsProof.Test262.TemporalDayEdge.prove
