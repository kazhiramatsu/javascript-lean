import Test262TemporalInlineOptions
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalInlineOptions.Examples
open Objects.Temporal

def accepts (helper : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helper)

example : orderOf [(.minutes,.int 119)] [(.hours,.int 2)] = -1 := by kernel_rfl
example : orderOf [(.minutes,.int 61)] [(.hours,.int 1)] = 1 := by kernel_rfl
example : requested (.factory .zonedDateTime) = [.disambiguation,.offset,.overflow] := by kernel_rfl
example : span [(.months,.int 1)] = false := by kernel_rfl
example : accepts false "assert.sameValue(Temporal.Duration.compare({minutes:2},{seconds:120},{}),0,\"checked\");\nassert.sameValue(Temporal.Duration.compare({minutes:2},{seconds:120},()=>{}),0,\"checked\");\n" = true := by kernel_rfl
example : accepts true "TemporalHelpers.assertPlainDate(Temporal.PlainDate.from({year:2018,month:2,day:30},{}),2018,2,\"M02\",28,\"checked\");\nTemporalHelpers.assertPlainDate(Temporal.PlainDate.from({year:2018,month:2,day:30},()=>{}),2018,2,\"M02\",28,\"checked\");\n" = true := by kernel_rfl
example : accepts true "TemporalHelpers.assertPlainMonthDay(Temporal.PlainMonthDay.from({monthCode:\"M03\",day:9},{}),\"M03\",9,\"checked\");\nTemporalHelpers.assertPlainMonthDay(Temporal.PlainMonthDay.from({monthCode:\"M03\",day:9},()=>{}),\"M03\",9,\"checked\");\n" = true := by kernel_rfl
example : accepts true "TemporalHelpers.assertPlainYearMonth(Temporal.PlainYearMonth.from({year:2022,monthCode:\"M07\"},{}),2022,7,\"M07\",\"checked\");\nTemporalHelpers.assertPlainYearMonth(Temporal.PlainYearMonth.from({year:2022,monthCode:\"M07\"},()=>{}),2022,7,\"M07\",\"checked\");\n" = true := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime();\nconst result1=instance.with({minute:20},{});\nTemporalHelpers.assertPlainTime(result1,0,20,0,0,0,0,\"checked\");\nconst result2=instance.with({minute:20},()=>{});\nTemporalHelpers.assertPlainTime(result2,0,20,0,0,0,0,\"checked\");\n" = true := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainDate(2020,1,31);\nconst result1=instance.add({months:1},{});\nTemporalHelpers.assertPlainDate(result1,2020,2,\"M02\",29,\"checked\");\nconst result2=instance.add({months:1},()=>{});\nTemporalHelpers.assertPlainDate(result2,2020,2,\"M02\",29,\"checked\");\n" = true := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainYearMonth(2020,1);\nconst result1=instance.subtract({months:1},{});\nTemporalHelpers.assertPlainYearMonth(result1,2019,12,\"M12\",\"checked\");\nconst result2=instance.subtract({months:1},()=>{});\nTemporalHelpers.assertPlainYearMonth(result2,2019,12,\"M12\",\"checked\");\n" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");\nconst result1=instance.with({day:2},{});\nassert.sameValue(result1.epochNanoseconds,86400000000000n,\"UTC\",\"checked\");\nconst result2=instance.with({day:2},()=>{});\nassert.sameValue(result2.epochNanoseconds,86400000000000n,\"UTC\",\"checked\");\n" = true := by kernel_rfl
example : accepts false "assert.sameValue(Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone:\"UTC\"},{}).epochNanoseconds,0n,\"UTC\",\"checked\");\nassert.sameValue(Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone:\"UTC\"},()=>{}).epochNanoseconds,0n,\"UTC\",\"checked\");\n" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainDateTime(1970,1,2);\nconst result1=instance.toZonedDateTime(\"UTC\",{});\nassert.sameValue(result1.epochNanoseconds,86400000000000n,\"checked\");\nconst result2=instance.toZonedDateTime(\"UTC\",()=>{});\nassert.sameValue(result2.epochNanoseconds,86400000000000n,\"checked\");\n" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");\nconst result1=instance.subtract({years:1},{});\nassert.sameValue(result1.epochNanoseconds,-31536000000000000n,\"UTC\",\"checked\");\nconst result2=instance.subtract({years:1},()=>{});\nassert.sameValue(result2.epochNanoseconds,-31536000000000000n,\"UTC\",\"checked\");\n" = true := by kernel_rfl
example : accepts false "assert.sameValue(Temporal.Duration.compare({minutes:2},{seconds:121},{}),0,\"checked\");\nassert.sameValue(Temporal.Duration.compare({minutes:2},{seconds:120},()=>{}),0,\"checked\");\n" = false := by kernel_rfl
example : accepts true "TemporalHelpers.assertPlainMonthDay(Temporal.PlainMonthDay.from({monthCode:\"M13\",day:9},{}),\"M03\",9,\"checked\");\nTemporalHelpers.assertPlainMonthDay(Temporal.PlainMonthDay.from({monthCode:\"M03\",day:9},()=>{}),\"M03\",9,\"checked\");\n" = false := by kernel_rfl
example : accepts true "TemporalHelpers.assertPlainYearMonth(Temporal.PlainYearMonth.from({monthCode:\"M07\"},{}),2022,7,\"M07\",\"checked\");\nTemporalHelpers.assertPlainYearMonth(Temporal.PlainYearMonth.from({year:2022,monthCode:\"M07\"},()=>{}),2022,7,\"M07\",\"checked\");\n" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainYearMonth(2020,1);\nconst result1=instance.subtract({months:1},{});\nTemporalHelpers.assertPlainYearMonth(result1,2019,12,\"M12\",\"checked\");\nconst result2=instance.subtract({months:1},()=>{});\nTemporalHelpers.assertPlainYearMonth(result1,2019,12,\"M12\",\"checked\");\n" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime();\nconst result1=instance.with({minute:20},{});\nTemporalHelpers.assertPlainTime(result1,0,20,0,0,0,0,\"checked\");\nconst result2=instance.with({minute:20},()\n=>{});\nTemporalHelpers.assertPlainTime(result2,0,20,0,0,0,0,\"checked\");\n" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainDate(2020,1,31);\nconst result1=instance.add({months:2},{});\nTemporalHelpers.assertPlainDate(result1,2020,2,\"M02\",29,\"checked\");\nconst result2=instance.add({months:1},()=>{});\nTemporalHelpers.assertPlainDate(result2,2020,2,\"M02\",29,\"checked\");\n" = false := by kernel_rfl
example : accepts false "assert.sameValue(Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone:\"PDT\"},{}).epochNanoseconds,0n,\"UTC\",\"checked\");\nassert.sameValue(Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone:\"UTC\"},()=>{}).epochNanoseconds,0n,\"UTC\",\"checked\");\n" = false := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainDateTime(1970,1,2);\nconst result1=instance.toZonedDateTime(\"UTC\",()=>{});\nassert.sameValue(result1.epochNanoseconds,86400000000000n,\"checked\");\nconst result2=instance.toZonedDateTime(\"UTC\",()=>{});\nassert.sameValue(result2.epochNanoseconds,86400000000000n,\"checked\");\n" = false := by kernel_rfl
example : accepts false "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");\nconst result1=instance.subtract({years:1},{});\nassert.sameValue(result1.epochNanoseconds,31536000000000000n,\"UTC\",\"checked\");\nconst result2=instance.subtract({years:1},()=>{});\nassert.sameValue(result2.epochNanoseconds,-31536000000000000n,\"UTC\",\"checked\");\n" = false := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainDate(2020,1,31);\nconst result1=instance.add({months:1},{});\nTemporalHelpers.assertPlainDate(result1,2020,2,\"M02\",29,\"checked\");\nconst result2=instance.add({months:1},()=>{});\nTemporalHelpers.assertPlainDate(result2,2020,2,\"M02\",29,\"checked\");\n" = false := by kernel_rfl

end JsProof.Test262.TemporalInlineOptions.Examples




#print axioms JsProof.Test262.TemporalInlineOptions.searchHit
#print axioms JsProof.Test262.TemporalInlineOptions.decoded
#print axioms JsProof.Test262.TemporalInlineOptions.constructed

#print axioms JsProof.Test262.TemporalInlineOptions.fixed
#print axioms JsProof.Test262.TemporalInlineOptions.ordered
#print axioms JsProof.Test262.TemporalInlineOptions.equal_iff
#print axioms JsProof.Test262.TemporalInlineOptions.method
#print axioms JsProof.Test262.TemporalInlineOptions.zoned
#print axioms JsProof.Test262.TemporalInlineOptions.calculated
#print axioms JsProof.Test262.TemporalInlineOptions.Parents.keep
#print axioms JsProof.Test262.TemporalInlineOptions.unrelated
#print axioms JsProof.Test262.TemporalInlineOptions.supply
#print axioms JsProof.Test262.TemporalInlineOptions.read
#print axioms JsProof.Test262.TemporalInlineOptions.readAll
#print axioms JsProof.Test262.TemporalInlineOptions.settingsRead
#print axioms JsProof.Test262.TemporalInlineOptions.Context.keep
#print axioms JsProof.Test262.TemporalInlineOptions.resolved
#print axioms JsProof.Test262.TemporalInlineOptions.prepared
#print axioms JsProof.Test262.TemporalInlineOptions.inputs
#print axioms JsProof.Test262.TemporalInlineOptions.shape
#print axioms JsProof.Test262.TemporalInlineOptions.matched
#print axioms JsProof.Test262.TemporalInlineOptions.result
#print axioms JsProof.Test262.TemporalInlineOptions.bindings
#print axioms JsProof.Test262.TemporalInlineOptions.resultSlot
#print axioms JsProof.Test262.TemporalInlineOptions.accepted
#print axioms JsProof.Test262.TemporalInlineOptions.step
#print axioms JsProof.Test262.TemporalInlineOptions.verified
#print axioms JsProof.Test262.TemporalInlineOptions.possible
#print axioms JsProof.Test262.TemporalInlineOptions.realized
#print axioms JsProof.Test262.TemporalInlineOptions.prove
