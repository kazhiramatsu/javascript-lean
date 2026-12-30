import Test262TemporalInterval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalInterval.Examples
open Objects.Temporal

def accepts (c : TemporalMove.Context) (xs : List String) :=
  (xs.mapM (read c)).any (verify c)

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = true := by kernel_rfl

example : accepts ⟨⟨.iso,.dateTime⟩,true⟩ [
  "const a=Temporal.PlainDateTime.from({year:2015,monthCode:\"M05\",day:2,hour:12,minute:34});",
  "const b=Temporal.PlainDateTime.from({year:2015,monthCode:\"M05\",day:16,hour:12,minute:34});",
  "const alias=a;",
  "var duration=alias.since(b,{largestUnit:\"weeks\"});\nTemporalHelpers.assertDuration(duration,0,0,-2,0,0,0,0,0,0,0,\"test\");"] = true := by kernel_rfl

example : accepts ⟨⟨.iso,.zoned⟩,false⟩ [
  "const a=Temporal.ZonedDateTime.from({year:2019,monthCode:\"M02\",day:19,hour:12,minute:34,timeZone:\"UTC\"});",
  "const b=Temporal.ZonedDateTime.from({year:2022,monthCode:\"M03\",day:24,hour:12,minute:34,timeZone:\"UTC\"});",
  "const alias=a;",
  "var duration=alias.until(b,{largestUnit:\"years\"});\nTemporalHelpers.assertDuration(duration,3,1,0,5,0,0,0,0,0,0,\"test\");"] = true := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,true⟩ [
  "const a=Temporal.PlainDate.from({year:2019,monthCode:\"M04\",day:19});",
  "const b=Temporal.PlainDate.from({year:2021,monthCode:\"M03\",day:23});",
  "const alias=a;",
  "var duration=alias.since(b,{largestUnit:\"months\"});\nTemporalHelpers.assertDuration(duration,0,-23,0,-4,0,0,0,0,0,0,\"test\");"] = true := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2020,monthCode:\"M03\",day:1});",
  "const b=Temporal.PlainDate.from({year:2020,monthCode:\"M02\",day:27});",
  "const alias=a;",
  "var duration=alias.until(b,{largestUnit:\"day\"});\nTemporalHelpers.assertDuration(duration,0,0,0,-3,0,0,0,0,0,0,\"test\");"] = true := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"months\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = true := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const duration=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=c;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=alias;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(b.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,12,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,true⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.since(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"months\"}),0,0,0,13,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{smallestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(b,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:2});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");mutate();"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.dateTime⟩,true⟩ [
  "const a=Temporal.PlainDateTime.from({year:2015,monthCode:\"M05\",day:2,hour:11,minute:34});",
  "const b=Temporal.PlainDateTime.from({year:2015,monthCode:\"M05\",day:16,hour:12,minute:34});",
  "const alias=a;",
  "var duration=alias.since(b,{largestUnit:\"weeks\"});\nTemporalHelpers.assertDuration(duration,0,0,-2,0,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.dateTime⟩,true⟩ [
  "const a=Temporal.PlainDateTime.from({year:2015,monthCode:\"M05\",day:2,hour:12,minute:34});",
  "const b=Temporal.PlainDateTime.from({year:2015,monthCode:\"M05\",day:16,hour:12,minute:34});",
  "const alias=a;",
  "var duration=alias.since(b,{largestUnit:\"weeks\"});\nTemporalHelpers.assertDuration(duration,0,0,-3,0,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.zoned⟩,false⟩ [
  "const a=Temporal.ZonedDateTime.from({year:2019,monthCode:\"M02\",day:19,hour:12,minute:34,timeZone:\"CET\"});",
  "const b=Temporal.ZonedDateTime.from({year:2022,monthCode:\"M03\",day:24,hour:12,minute:34,timeZone:\"UTC\"});",
  "const alias=a;",
  "var duration=alias.until(b,{largestUnit:\"years\"});\nTemporalHelpers.assertDuration(duration,3,1,0,5,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.zoned⟩,false⟩ [
  "const a=Temporal.PlainDateTime.from({year:2019,monthCode:\"M02\",day:19,hour:12,minute:34,timeZone:\"UTC\"});",
  "const b=Temporal.ZonedDateTime.from({year:2022,monthCode:\"M03\",day:24,hour:12,minute:34,timeZone:\"UTC\"});",
  "const alias=a;",
  "var duration=alias.until(b,{largestUnit:\"years\"});\nTemporalHelpers.assertDuration(duration,3,1,0,5,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.zoned⟩,false⟩ [
  "const a=Temporal.ZonedDateTime.from({year:2019,monthCode:\"M02\",day:19,hour:12,minute:34,timeZone:\"UTC\"});",
  "const b=Temporal.ZonedDateTime.from({year:2022,monthCode:\"M03\",day:24,hour:12,minute:34,timeZone:\"UTC\"});",
  "const alias=a;",
  "var d=alias.until(b,{largestUnit:\"years\"});\nTemporalHelpers.assertDuration(duration,3,1,0,5,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,true⟩ [
  "const a=Temporal.PlainDate.from({year:2019,monthCode:\"M04\",day:19});",
  "const b=Temporal.PlainDate.from({year:2021,monthCode:\"M03\",day:23});",
  "const alias=a;",
  "var duration=alias.since(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,-23,0,-4,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

example : accepts ⟨⟨.iso,.date⟩,false⟩ [
  "const a=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:0});",
  "const b=Temporal.PlainDate.from({year:2015,monthCode:\"M05\",day:16});",
  "const alias=a;",
  "TemporalHelpers.assertDuration(alias.until(b,{largestUnit:\"days\"}),0,0,0,14,0,0,0,0,0,0,\"test\");",
  "var duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");",
  "duration=alias.until(b,{largestUnit:\"days\"});\nTemporalHelpers.assertDuration(duration,0,0,0,14,0,0,0,0,0,0,\"test\");"] = false := by kernel_rfl

end JsProof.Test262.TemporalInterval.Examples

#print axioms JsProof.Test262.TemporalInterval.setup
#print axioms JsProof.Test262.TemporalInterval.globalAfterInit
#print axioms JsProof.Test262.TemporalInterval.acquired
#print axioms JsProof.Test262.TemporalInterval.bindDate
#print axioms JsProof.Test262.TemporalInterval.returned
#print axioms JsProof.Test262.TemporalInterval.stores
#print axioms JsProof.Test262.TemporalInterval.execute
#print axioms JsProof.Test262.TemporalInterval.realized
#print axioms JsProof.Test262.TemporalInterval.verified
#print axioms JsProof.Test262.TemporalInterval.Staged.join
#print axioms JsProof.Test262.TemporalInterval.Staged.finish
#print axioms JsProof.Test262.TemporalInterval.Staged.pass
