import Test262TemporalFast
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalFast.Examples
open Objects.Temporal Fast

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "TemporalHelpers.checkToTemporalInstantFastPath((date)=>{const instant=new Temporal.Instant(1_000_000_000_987_654_320n);const result=instant.until(date);assert.sameValue(result.total({unit:\"nanoseconds\"}),1);});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalPlainDateTimeFastPath((datetime,calendar)=>{const date=new Temporal.PlainDateTime(2000,5,2,0,0,0,0,0,13,calendar);const result=date.until(datetime);assert.sameValue(result.total({unit:\"nanoseconds\"}),-13,\"elapsed\");});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkPlainDateTimeConversionFastPath((date)=>{const datetime=new Temporal.PlainDate(2000,5,2);assert(datetime.equals(date));});" = true := by kernel_rfl
example : accepts "const earlierDate=new Temporal.PlainDate(1900,1,1);const laterDate=new Temporal.PlainDate(2100,3,1);TemporalHelpers.checkPlainDateTimeConversionFastPath((date)=>{const result=Temporal.PlainDate.compare(earlierDate,date);assert.sameValue(result,-1);},\"a\");TemporalHelpers.checkPlainDateTimeConversionFastPath((date)=>{const result=Temporal.PlainDate.compare(laterDate,date);assert.sameValue(result,1);},\"b\");" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalPlainDateTimeFastPath((datetime)=>{const result=Temporal.PlainDateTime.from(datetime);TemporalHelpers.assertPlainDateTime(result,2000,5,\"M05\",2,0,0,0,0,0,0);assert.sameValue(result.calendarId,\"iso8601\");});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkPlainDateTimeConversionFastPath((datetime)=>{const result=Temporal.PlainTime.from(datetime);TemporalHelpers.assertPlainTime(result,12,34,56,987,654,321,\"fraction\");});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkPlainDateTimeConversionFastPath((datetime)=>{const result=Temporal.PlainTime.from(datetime);TemporalHelpers.assertPlainTime(result,12,34,56,987,654,322);});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalInstantFastPath((date)=>{const instant=new Temporal.Instant(1_000_000_000_987_654_320n);const result=instant.since(date);assert.sameValue(result.total({unit:\"nanoseconds\"}),1);});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalPlainDateTimeFastPath((datetime)=>{const date=new Temporal.PlainDateTime(2000,5,2,0,0,0,0,0,0,calendar);assert(date.equals(datetime));});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalPlainDateTimeFastPath((datetime)=>{const result=Temporal.PlainDateTime.from(datetime);TemporalHelpers.assertPlainDateTime(result,2000,5,\"M05\",2,0,0,0,0,0,0);assert.sameValue(result.calendarId,\"gregory\");});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkPlainDateTimeConversionFastPath((datetime)=>{datetime.hour;const result=Temporal.PlainTime.from(datetime);TemporalHelpers.assertPlainTime(result,12,34,56,987,654,321);});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkPlainDateTimeConversionFastPath((datetime)\n=>{const result=Temporal.PlainTime.from(datetime);TemporalHelpers.assertPlainTime(result,12,34,56,987,654,321);});" = false := by kernel_rfl
example : accepts "const sameDate=new Temporal.PlainDate(2000,5,2);TemporalHelpers.checkPlainDateTimeConversionFastPath((sameDate)=>{const result=Temporal.PlainDate.compare(sameDate,sameDate);assert.sameValue(result,0);});" = false := by kernel_rfl
example : accepts "const sameDate=new Temporal.PlainDate(2000,5,2);TemporalHelpers.checkPlainDateTimeConversionFastPath((date)=>{const result=Temporal.PlainDate.compare(date,laterDate);assert.sameValue(result,0);});" = false := by kernel_rfl

end JsProof.Test262.TemporalFast.Examples

#print axioms JsProof.Objects.Temporal.Fast.add
#print axioms JsProof.Objects.Temporal.Fast.unused
#print axioms JsProof.Objects.Temporal.Fast.install
#print axioms JsProof.Objects.Temporal.Fast.projected
#print axioms JsProof.Objects.Temporal.Fast.prepare
#print axioms JsProof.Objects.Temporal.Fast.Prepared.after
#print axioms JsProof.Test262.TemporalFast.Helper.unique
#print axioms JsProof.Test262.TemporalFast.given
#print axioms JsProof.Test262.TemporalFast.Given.available
#print axioms JsProof.Test262.TemporalFast.computed
#print axioms JsProof.Test262.TemporalFast.total
#print axioms JsProof.Test262.TemporalFast.Frame.more
#print axioms JsProof.Test262.TemporalFast.content
#print axioms JsProof.Test262.TemporalFast.establish
#print axioms JsProof.Test262.TemporalFast.good
#print axioms JsProof.Test262.TemporalFast.enabled
#print axioms JsProof.Test262.TemporalFast.enter
#print axioms JsProof.Test262.TemporalFast.Entered.peerValid
#print axioms JsProof.Test262.TemporalFast.conversions
#print axioms JsProof.Test262.TemporalFast.invoke
#print axioms JsProof.Test262.TemporalFast.verified
#print axioms JsProof.Test262.TemporalFast.realized


#print axioms JsProof.Test262.TemporalFast.prove
