import Test262TemporalResolution
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalResolution.Examples
open Objects.Temporal Resolution

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.since(earlier,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>later.since(earlier,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDateTime(2016,11,1,9,1,3,7,8,9);const later=new Temporal.PlainDateTime(2018,2,12,18,7,9,1,2,3);const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDateTime(2016,11,1,9,1,3,7,8,9);const later=new Temporal.PlainDateTime(2018,2,12,18,7,9,1,2,3);const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.since(earlier,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDateTime(2016,11,1,9,1,3,7,8,9);const later=new Temporal.PlainDateTime(2018,2,12,18,7,9,1,2,3);const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDateTime(2016,11,1,9,1,3,7,8,9);const later=new Temporal.PlainDateTime(2018,2,12,18,7,9,1,2,3);const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>later.since(earlier,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.ZonedDateTime(11001n,\"UTC\");const later=new Temporal.ZonedDateTime(86400001234567891n,\"UTC\");const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.ZonedDateTime(11001n,\"UTC\");const later=new Temporal.ZonedDateTime(86400001234567891n,\"UTC\");const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.since(earlier,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.ZonedDateTime(11001n,\"UTC\");const later=new Temporal.ZonedDateTime(86400001234567891n,\"UTC\");const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.ZonedDateTime(11001n,\"UTC\");const later=new Temporal.ZonedDateTime(86400001234567891n,\"UTC\");const validUnits=[\"year\",\"month\",\"week\",\"day\",\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>later.since(earlier,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainYearMonth(2008,1);const later=new Temporal.PlainYearMonth(2010,4);const validUnits=[\"year\",\"month\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainYearMonth(2008,1);const later=new Temporal.PlainYearMonth(2010,4);const validUnits=[\"year\",\"month\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.since(earlier,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainYearMonth(2008,1);const later=new Temporal.PlainYearMonth(2010,4);const validUnits=[\"year\",\"month\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainYearMonth(2008,1);const later=new Temporal.PlainYearMonth(2010,4);const validUnits=[\"year\",\"month\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>later.since(earlier,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(2n);const later=new Temporal.Instant(86400000000000019n);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(2n);const later=new Temporal.Instant(86400000000000019n);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.since(earlier,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(2n);const later=new Temporal.Instant(86400000000000019n);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(2n);const later=new Temporal.Instant(86400000000000019n);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>later.since(earlier,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainTime(4,6,8);const later=new Temporal.PlainTime(15,35,1,0,1,9);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainTime(4,6,8);const later=new Temporal.PlainTime(15,35,1,0,1,9);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.since(earlier,{largestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainTime(4,6,8);const later=new Temporal.PlainTime(15,35,1,0,1,9);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainTime(4,6,8);const later=new Temporal.PlainTime(15,35,1,0,1,9);const validUnits=[\"hour\",\"minute\",\"second\",\"millisecond\",\"microsecond\",\"nanosecond\"];TemporalHelpers.checkPluralUnitsAccepted((smallestUnit)=>later.since(earlier,{smallestUnit}),validUnits);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"hour\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"hours\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"month\",\"days\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"Year\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"monthz\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"weeks\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"second\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{smallestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)\n=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>later.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),[]);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);x;" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[,\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.checkPluralUnitsAccepted((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.PlainDate(2004,2,10);const later=new Temporal.PlainDate(2007,11,1);const validUnits=[\"year\",\"month\",\"week\",\"day\"];TemporalHelpers.assertDuration((largestUnit)=>earlier.until(later,{largestUnit}),validUnits);" = false := by kernel_rfl
example : field (0) = some (0) := by kernel_rfl
example : field (9007199254740991) = some (9007199254740991) := by kernel_rfl
example : field (9007199254740993) = some (9007199254740992) := by kernel_rfl
example : field (-9007199254740995) = some (-9007199254740996) := by kernel_rfl
example : field (18446744073709551) = some (18446744073709552) := by kernel_rfl
example : save {microseconds := 18446744073709551, nanoseconds := 616} =
    some {microseconds := 18446744073709552, nanoseconds := 616} := by kernel_rfl
example : save {microseconds := -1, nanoseconds := 616} = none := by kernel_rfl

end JsProof.Test262.TemporalResolution.Examples

#print axioms JsProof.Objects.Temporal.Resolution.captured
#print axioms JsProof.Objects.Temporal.Resolution.Captured.unique
#print axioms JsProof.Objects.Temporal.Resolution.safe
#print axioms JsProof.Objects.Temporal.Resolution.guard_true
#print axioms JsProof.Objects.Temporal.Resolution.saved
#print axioms JsProof.Objects.Temporal.Resolution.weeks_exact
#print axioms JsProof.Objects.Temporal.Resolution.split_map
#print axioms JsProof.Objects.Temporal.Resolution.elapsed_eq
#print axioms JsProof.Objects.Temporal.Resolution.decomposed
#print axioms JsProof.Objects.Temporal.Resolution.names
#print axioms JsProof.Objects.Temporal.Resolution.computed
#print axioms JsProof.Objects.Temporal.Resolution.alias
#print axioms JsProof.Objects.Temporal.Resolution.equivalent
#print axioms JsProof.Objects.Temporal.Resolution.agreement
#print axioms JsProof.Test262.TemporalResolution.reads
#print axioms JsProof.Test262.TemporalResolution.call
#print axioms JsProof.Test262.TemporalResolution.Call.fresh
#print axioms JsProof.Test262.TemporalResolution.compare
#print axioms JsProof.Test262.TemporalResolution.loop
#print axioms JsProof.Test262.TemporalResolution.verified
#print axioms JsProof.Test262.TemporalResolution.realized
#print axioms JsProof.Test262.TemporalResolution.prove
