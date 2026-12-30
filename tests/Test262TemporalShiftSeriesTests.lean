import Test262TemporalShiftSeries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalShiftSeries.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.subtract(duration),0,0,0,0,0,0,0,0,0,0);TemporalHelpers.assertDuration(duration.add({minute:1,hours:19}),0,0,0,2,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(1992,4,2);TemporalHelpers.assertPlainDate(date.subtract({hours:4_8}),1992,3,\"M03\",31);" = true := by kernel_rfl
example : accepts "const instance=Temporal.PlainYearMonth.from(\"1992-11\");const diff=Temporal.Duration.from(\"P2Y3M\");TemporalHelpers.assertPlainYearMonth(instance.add(diff),1995,2,\"M02\",\"ok\");" = true := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from({hour:21,second:9});const result=time.add(new Temporal.Duration(0,0,0,1,4));TemporalHelpers.assertPlainTime(result,1,0,9,0,0,0);" = true := by kernel_rfl
example : accepts "TemporalHelpers.assertPlainTime(Temporal.PlainTime.from(\"14:23:34.555666777\").subtract(\"PT3M\"),14,20,34,555,666,777);" = true := by kernel_rfl
example : accepts "const dt=Temporal.PlainDateTime.from({year:2024,month:2,day:29,hour:22});TemporalHelpers.assertPlainDateTime(dt.add({hours:3}),2024,3,\"M03\",1,1,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from(\"P2DT0.000000001S\");TemporalHelpers.assertDuration(duration.subtract(duration),0,0,0,0,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const duration=Temporal.Duration.from({hours:3,minutes:21});TemporalHelpers.assertDuration(duration.subtract(duration),0,0,0,0,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(1992,4,2);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.subtract(duration),0,0,0,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.subtract(less),0,0,0,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.add(duration),0,0,0,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.add({minute:1,hour:19}),0,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.add({minutes:1,hours:19}),0,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.add({minute:1,hours:19,hours:19}),0,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const duration=new Temporal.Duration(0,0,0,1,5);TemporalHelpers.assertDuration(duration.subtract(duration),-0,0,0,0,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(1992,4,2);TemporalHelpers.assertPlainDate(date.subtract({hours:24}),1992,3,\"M03\",31);" = false := by kernel_rfl
example : accepts "const instance=Temporal.PlainYearMonth.from(\"1992-11\");const diff=Temporal.Duration.from(\"P2Y3M\");TemporalHelpers.assertPlainYearMonth(instance.add(diff),1995,2,\"M12\",\"ok\");" = false := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from({hour:21,second:9});const result=time.add(new Temporal.Duration(0,0,0,1,4));TemporalHelpers.assertPlainTime(time,1,0,9,0,0,0);" = false := by kernel_rfl
example : accepts "TemporalHelpers.assertPlainTime(Temporal.PlainTime.from(\"14:23:34.555666777\").subtract(\"M3\"),14,20,34,555,666,777);" = false := by kernel_rfl
example : accepts "const dt=Temporal.PlainDateTime.from({year:2024,month:2,day:29,hour:22});TemporalHelpers.assertPlainDateTime(dt.add({hours:3}),2024,3,\"M03\",1,2,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const dt=Temporal.PlainDateTime.from({year:2024,month:2,day:29,hour:22});TemporalHelpers.assertPlainDateTime(dt.add({hours:3}),2024,3,\"M03\",1,1,0,0,0,0,0);bad;" = false := by kernel_rfl
example : accepts "const date=new Temporal.PlainDate(1992,4,2);TemporalHelpers.assertPlainDate(date.subtract({hours:04_8}),1992,3,\"M03\",31);" = false := by kernel_rfl
example : accepts "" = false := by kernel_rfl

end JsProof.Test262.TemporalShiftSeries.Examples




#print axioms JsProof.Test262.TemporalShiftSeries.Api.keep
#print axioms JsProof.Test262.TemporalShiftSeries.Context.keep
#print axioms JsProof.Test262.TemporalShiftSeries.Api.path
#print axioms JsProof.Test262.TemporalShiftSeries.here
#print axioms JsProof.Test262.TemporalShiftSeries.other
#print axioms JsProof.Test262.TemporalShiftSeries.witness
#print axioms JsProof.Test262.TemporalShiftSeries.found
#print axioms JsProof.Test262.TemporalShiftSeries.contents
#print axioms JsProof.Test262.TemporalShiftSeries.parsed
#print axioms JsProof.Test262.TemporalShiftSeries.prepare
#print axioms JsProof.Test262.TemporalShiftSeries.inputStep
#print axioms JsProof.Test262.TemporalShiftSeries.create
#print axioms JsProof.Test262.TemporalShiftSeries.Locals.keep
#print axioms JsProof.Test262.TemporalShiftSeries.Locals.push
#print axioms JsProof.Test262.TemporalShiftSeries.Locals.used
#print axioms JsProof.Test262.TemporalShiftSeries.evaluate
#print axioms JsProof.Test262.TemporalShiftSeries.argument
#print axioms JsProof.Test262.TemporalShiftSeries.convert
#print axioms JsProof.Test262.TemporalShiftSeries.accepted
#print axioms JsProof.Test262.TemporalShiftSeries.defaults
#print axioms JsProof.Test262.TemporalShiftSeries.distinct
#print axioms JsProof.Test262.TemporalShiftSeries.invoke
#print axioms JsProof.Test262.TemporalShiftSeries.execute
#print axioms JsProof.Test262.TemporalShiftSeries.verified
#print axioms JsProof.Test262.TemporalShiftSeries.realized
#print axioms JsProof.Test262.TemporalShiftSeries.chosen
#print axioms JsProof.Test262.TemporalShiftSeries.prove
