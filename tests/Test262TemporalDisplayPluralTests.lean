import Test262TemporalDisplayPlural
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDisplayPlural.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"second\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const instant=new Temporal.Duration(2,3,4,5,6,7,8,9);const validUnits=[\"millisecond\",\"microsecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const instant=new Temporal.ZonedDateTime(1_020_002_030_100_191_734n,\"UTC\");const validUnits=[\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const instant=new Temporal.Instant(-27n);const validUnits=[\"minute\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const instant=new Temporal.PlainDateTime(2019,4,1);const validUnits=[\"microsecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"seconds\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"second\",\"hour\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.Duration(2,3,4,5,6,7,8,9);const validUnits=[\"minute\",\"microsecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"second\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>other.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"second\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"second\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)\n=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(3,17,12,363);const validUnits=[\"second\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),[]);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(24);const validUnits=[\"second\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainTime(8);const validUnits=[];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const instant=new Temporal.PlainDate(2010,2,13);const validUnits=[\"second\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>instant.toString({smallestUnit}),validUnits);" = false := by kernel_rfl

end JsProof.Test262.TemporalDisplayPlural.Examples

#print axioms JsProof.Test262.TemporalDisplayPlural.answer
#print axioms JsProof.Test262.TemporalDisplayPlural.spelling
#print axioms JsProof.Test262.TemporalDisplayPlural.equivalent
#print axioms JsProof.Test262.TemporalDisplayPlural.Holds.keep
#print axioms JsProof.Test262.TemporalDisplayPlural.Holds.read
#print axioms JsProof.Test262.TemporalDisplayPlural.compared
#print axioms JsProof.Test262.TemporalDisplayPlural.Context.keep
#print axioms JsProof.Test262.TemporalDisplayPlural.pair
#print axioms JsProof.Test262.TemporalDisplayPlural.loop

#print axioms JsProof.Test262.TemporalDisplayPlural.build
#print axioms JsProof.Test262.TemporalDisplayPlural.verified
#print axioms JsProof.Test262.TemporalDisplayPlural.realized
#print axioms JsProof.Test262.TemporalDisplayPlural.prove
