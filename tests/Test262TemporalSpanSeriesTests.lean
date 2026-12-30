import Test262TemporalSpanSeries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalSpanSeries.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const earlier=new Temporal.Instant(1n);const later=new Temporal.Instant(9_007_199_254_740_994n);TemporalHelpers.assertDuration(later.since(earlier,{largestUnit:\"nanoseconds\"}),0,0,0,0,0,0,0,0,0,9007199254740992);" = true := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(Temporal.PlainTime.from(\"08:04:59\").until(new Temporal.PlainTime(8,9,0)),0,0,0,0,0,4,1,0,0,0,\"time\");" = true := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(Temporal.PlainDate.from(\"1990-02-28\").until(\"1990-03-01\"),0,0,0,1,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(new Temporal.PlainYearMonth(2008,12).since(new Temporal.PlainYearMonth(2009,12),{largestUnit:\"months\"}),0,-12,0,0,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(2016,9,2);const laterDate=new Temporal.PlainDate(2016,8,11);TemporalHelpers.assertDuration(date.until(laterDate,{largestUnit:\"weeks\"}),0,0,/*weeks*/-3,-1,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2006,5,1,21,7);const largestUnit=\"day\";const result=dt.since(new Temporal.PlainDateTime(2006,5,3,2,2),{largestUnit,smallestUnit:\"hour\",roundingMode:\"ceil\"});TemporalHelpers.assertDuration(result,0,0,0,-1,-4,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(0n,\"+03:00\");TemporalHelpers.assertDuration(datetime.until(Temporal.ZonedDateTime.from(\"1971-01-01T03:00+03:00[+03:00]\"),{largestUnit:\"year\"}),1,0,0,0,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const feb20=Temporal.Instant.from(\"2018-04-02T00:14Z\");TemporalHelpers.assertDuration(feb20.until(Temporal.Instant.from(\"2018-04-02T00:15Z\"),()=>{}),0,0,0,0,0,0,60,0,0,0);" = true := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(1n);const later=new Temporal.Instant(9_007_199_254_740_994n);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(1n);const later=new Temporal.Instant(9_007_199_254_740_994n);TemporalHelpers.assertDuration(later.since(earlier,{largestUnit:\"nanoseconds\"}),0,0,0,0,0,0,0,0,0,9007199254740994);" = false := by kernel_rfl
example : accepts "const earlier=new Temporal.Instant(1n);const later=new Temporal.Instant(9_007_199_254_740_994n);TemporalHelpers.assertDuration(later.since(earlier,{largestUnit:\"seconds\"}),0,0,0,0,0,0,0,0,0,9007199254740992);" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(later.since(earlier,{largestUnit:\"nanoseconds\"}),0,0,0,0,0,0,0,0,0,9007199254740992);" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(Temporal.PlainTime.from(\"08:04:59\").until(new Temporal.PlainTime(8,9,0)),0,0,0,0,0,3,1,0,0,0,\"time\");" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(Temporal.PlainDate.from(\"1990-02-28\").until(\"1990-03-01\"),0,0,0,-0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertDuration(new Temporal.PlainYearMonth(2008,12).since(new Temporal.PlainYearMonth(2009,12),{largestUnit:\"hours\"}),0,-12,0,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(2016,9,2);const laterDate=new Temporal.PlainDate(2016,8,11);TemporalHelpers.assertDuration(date.until(laterDate,{largestUnit:\"weeks\"}),0,0,/*weeks*/-3,1,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2006,5,1,21,7);const largestUnit=\"day\";const result=dt.since(new Temporal.PlainDateTime(2006,5,3,2,2),{largestUnit,smallestUnit:\"hour\",roundingMode:\"floor\"});TemporalHelpers.assertDuration(result,0,0,0,-1,-4,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2006,5,1,21,7);const result=dt.since(new Temporal.PlainDateTime(2006,5,3,2,2),{largestUnit,smallestUnit:\"hour\",roundingMode:\"ceil\"});TemporalHelpers.assertDuration(result,0,0,0,-1,-4,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2006,5,1,21,7);const largestUnit=\"day\";const result=dt.since(new Temporal.PlainDateTime(2006,5,3,2,2),{largestUnit,smallestUnit:\"hour\",roundingMode:\"ceil\"});TemporalHelpers.assertDuration(date,0,0,0,-1,-4,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(0n,\"-03:00\");TemporalHelpers.assertDuration(datetime.until(Temporal.ZonedDateTime.from(\"1971-01-01T03:00+03:00[+03:00]\"),{largestUnit:\"year\"}),1,0,0,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const feb20=Temporal.Instant.from(\"2018-04-02T00:14Z\");TemporalHelpers.assertDuration(feb20.until(Temporal.Instant.from(\"2018-04-02T00:15Z\"),1),0,0,0,0,0,0,60,0,0,0);" = false := by kernel_rfl
example : accepts "const datetime=new Temporal.ZonedDateTime(0n,\"+03:00\");TemporalHelpers.assertDuration(datetime.until(Temporal.ZonedDateTime.from(\"1971-01-01T03:00+03:00[+03:00]\"),{largestUnit:\"year\"}),1,0,0,0,0,0,0,0,0,0);bad;" = false := by kernel_rfl
example : accepts "const feb20=Temporal.Instant.from(\"2018-04-02T00:14Z\");TemporalHelpers.assertDuration(feb20.until(Temporal.Instant.from(\"2018-04-02T00:15Z\"),()=>{}),0,0,0,0,0,0,60,0,0,0);const feb20=Temporal.Instant.from(\"2018-04-02T00:14Z\");TemporalHelpers.assertDuration(feb20.until(Temporal.Instant.from(\"2018-04-02T00:15Z\"),()=>{}),0,0,0,0,0,0,60,0,0,0);" = false := by kernel_rfl
example : accepts "" = false := by kernel_rfl

end JsProof.Test262.TemporalSpanSeries.Examples

#print axioms JsProof.Objects.Temporal.SpanSeries.selected
#print axioms JsProof.Objects.Temporal.SpanSeries.fixed_correct
#print axioms JsProof.Objects.Temporal.SpanSeries.local_time
#print axioms JsProof.Objects.Temporal.SpanSeries.calendar_correct
#print axioms JsProof.Objects.Temporal.SpanSeries.result
#print axioms JsProof.Test262.TemporalSpanSeries.trace
#print axioms JsProof.Test262.TemporalSpanSeries.explain
#print axioms JsProof.Test262.TemporalSpanSeries.read_options
#print axioms JsProof.Test262.TemporalSpanSeries.observed
#print axioms JsProof.Test262.TemporalSpanSeries.correct
#print axioms JsProof.Test262.TemporalSpanSeries.path
#print axioms JsProof.Test262.TemporalSpanSeries.built
#print axioms JsProof.Test262.TemporalSpanSeries.Home.keep
#print axioms JsProof.Test262.TemporalSpanSeries.here
#print axioms JsProof.Test262.TemporalSpanSeries.operand
#print axioms JsProof.Test262.TemporalSpanSeries.ValueOf.kept
#print axioms JsProof.Test262.TemporalSpanSeries.call
#print axioms JsProof.Test262.TemporalSpanSeries.runs


#print axioms JsProof.Test262.TemporalSpanSeries.verified
#print axioms JsProof.Test262.TemporalSpanSeries.prove
