import Test262TemporalRoundUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRoundUnits.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const time = new Temporal.PlainTime(23,55,5);const validUnits=['hour', 'second', 'nanosecond',];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round({smallestUnit}),validUnits);TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round(smallestUnit),validUnits);" = true := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(-3_000_000_001n,\"UTC\");const validUnits=[\"day\",\"hour\",\"second\"];validUnits.forEach((smallestUnit)=>{const full=instance.round({smallestUnit});const shorthand=instance.round(smallestUnit);TemporalHelpers.assertZonedDateTimesEqual(shorthand,full,`\"${smallestUnit}\" as first argument to round is equivalent to options bag`);});" = true := by kernel_rfl
example : accepts "const inst=new Temporal.Instant(2_345_678_901n);[\"hour\",\"second\"].forEach(smallestUnit=>{TemporalHelpers.assertInstantsEqual(inst.round({smallestUnit}),inst.round({smallestUnit:`${ smallestUnit }s`}));});" = true := by kernel_rfl
example : accepts "const inst=new Temporal.Instant(2_345_678_901n);[\"hour\",\"second\"].forEach(smallestUnit=>{TemporalHelpers.assertInstantsEqual(inst.round(smallestUnit),inst.round({smallestUnit}));});" = true := by kernel_rfl
example : accepts "const time = new Temporal.PlainTime(23,55,5);const validUnits=['day', 'second', 'nanosecond',];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round({smallestUnit}),validUnits);TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round(smallestUnit),validUnits);" = false := by kernel_rfl
example : accepts "const time = new Temporal.PlainTime(23,55,5);const validUnits=['hours', 'second', 'nanosecond',];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round({smallestUnit}),validUnits);TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round(smallestUnit),validUnits);" = false := by kernel_rfl
example : accepts "const time = new Temporal.PlainTime(23,55,5);const validUnits=['hour', 'seconD', 'nanosecond',];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round({smallestUnit}),validUnits);TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round(smallestUnit),validUnits);" = false := by kernel_rfl
example : accepts "const time = new Temporal.PlainTime(23,55,5);const validUnits=['hour', 'second', 'nanosecond',];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>time.round(smallestUnit),validUnits);" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(-3_000_000_001n,\"UTC\");const validUnits=[\"day\",\"hour\",\"second\"];validUnits.forEach((smallestUnit)=>{const full=instance.round({smallestUnit});const shorthand=instance.round(smallestUnit);TemporalHelpers.assertZonedDateTimesEqual(full,shorthand,`\"${smallestUnit}\" as first argument to round is equivalent to options bag`);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(-3_000_000_001n,\"UTC\");const validUnits=[\"day\",\"hour\",\"second\"];validUnits.forEach((smallestUnit)=>{const full=instance.round({smallestUnit});const shorthand=instance.round(smallestUnit);TemporalHelpers.assertZonedDateTimesEqual(shorthand,full,`\"${unit}\" as first argument to round is equivalent to options bag`);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(-3_000_000_001n,\"UTC\");const validUnits=[];validUnits.forEach((smallestUnit)=>{const full=instance.round({smallestUnit});const shorthand=instance.round(smallestUnit);TemporalHelpers.assertZonedDateTimesEqual(shorthand,full,`\"${smallestUnit}\" as first argument to round is equivalent to options bag`);});" = false := by kernel_rfl
example : accepts "const inst=new Temporal.Instant(2_345_678_901n);[\"hour\",\"second\"].forEach(smallestUnit=>{TemporalHelpers.assertInstantsEqual(inst.round({smallestUnit}),inst.round({smallestUnit:`${ smallestUnit }S`}));});" = false := by kernel_rfl
example : accepts "const inst=new Temporal.Instant(2_345_678_901n);[\"hour\",\"second\"].forEach(smallestUnit\n=>{TemporalHelpers.assertInstantsEqual(inst.round(smallestUnit),inst.round({smallestUnit}));});" = false := by kernel_rfl

end JsProof.Test262.TemporalRoundUnits.Examples

#print axioms JsProof.Test262.TemporalRoundUnits.order
#print axioms JsProof.Test262.TemporalRoundUnits.answer
#print axioms JsProof.Test262.TemporalRoundUnits.Answer.family
#print axioms JsProof.Test262.TemporalRoundUnits.equivalent
#print axioms JsProof.Test262.TemporalRoundUnits.both
#print axioms JsProof.Test262.TemporalRoundUnits.literal
#print axioms JsProof.Test262.TemporalRoundUnits.isolated
#print axioms JsProof.Test262.TemporalRoundUnits.prepare
#print axioms JsProof.Test262.TemporalRoundUnits.Context.keep
#print axioms JsProof.Test262.TemporalRoundUnits.call
#print axioms JsProof.Test262.TemporalRoundUnits.Call.fresh
#print axioms JsProof.Test262.TemporalRoundUnits.compare
#print axioms JsProof.Test262.TemporalRoundUnits.loop
#print axioms JsProof.Test262.TemporalRoundUnits.visits
#print axioms JsProof.Test262.TemporalRoundUnits.verified
#print axioms JsProof.Test262.TemporalRoundUnits.realized

#print axioms JsProof.Test262.TemporalRoundUnits.prove
