import Test262TemporalDurationString
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationString.Checks

def admitted (helper : Bool) (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return check helper p

theorem elapsed : admitted false r#"const epoch=new Temporal.Instant(42n);
assert.sameValue(epoch.add("PT1.000000001S").epochNanoseconds,1_000_000_043n,"clock");"# = true := by kernel_rfl

theorem zoned : admitted false r#"const epoch = new Temporal.ZonedDateTime(0n,"UTC");
const result=epoch.subtract("PT1.125M");
assert.sameValue(result.epochNanoseconds,-67_500_000_000n,"before epoch");"# = true := by kernel_rfl

theorem compare : admitted false r#"const expectedA=new Temporal.Duration(0,0,0,0,0,-3,-30);
const resultL=Temporal.Duration.compare("-PT3.5M",expectedA);
assert.sameValue(resultL,0,"left");
assert.sameValue(Temporal.Duration.compare(expectedA,"-PT3.5M"),0,"right");"# = true := by kernel_rfl

theorem raw : admitted true r#"const result=Temporal.Duration.from("P4Y1D"+"T7H90M24.000000001S");
TemporalHelpers.assertDuration(result,4,0,0,1,7,90,24,0,0,1,"fields");"# = true := by kernel_rfl

theorem large_hours : admitted true r#"const blank=new Temporal.Duration();
TemporalHelpers.assertDuration(blank.add("PT25.5H"),0,0,0,0,25,30,0,0,0,0,"hours");"# = true := by kernel_rfl

theorem large_minutes : admitted true r#"const blank=new Temporal.Duration();
const result=blank.subtract("PT1500.025M");
TemporalHelpers.assertDuration(result,0,0,0,0,0,-1500,-1,-500,0,0,"minutes");"# = true := by kernel_rfl

theorem time : admitted true r#"const midnight=new Temporal.PlainTime();
TemporalHelpers.assertPlainTime(midnight.add("-PT25.5H"),22,30,0,0,0,0,"wrapped");"# = true := by kernel_rfl

theorem date : admitted true r#"const instance = new Temporal.PlainDate(2001,3,1);
TemporalHelpers.assertPlainDate(instance.subtract("PT24.55H"),2001,2,"M02",28,"yesterday");"# = true := by kernel_rfl

theorem stamp : admitted true r#"const datetime=new Temporal.PlainDateTime(2000,3,1);
TemporalHelpers.assertPlainDateTime(datetime.add("-PT0.125H"),2000,2,"M02",29,23,52,30,0,0,0,"before");"# = true := by kernel_rfl

theorem minute_twice : admitted false r#"const expectedA=new Temporal.Duration(0,0,0,0,0,-3,-30);
const resultL=Temporal.Duration.compare("-PT3.5M",expectedA);
assert.sameValue(resultL,0,"left");
assert.sameValue(Temporal.Duration.compare("-PT3.5M",expectedA),0,"second argument");"# = true := by kernel_rfl

theorem epoch_offset : admitted false r#"const epoch=new Temporal.Instant(42n);
assert.sameValue(epoch.add("PT1.000000001S").epochNanoseconds,1_000_000_044n,"clock");"# = false := by kernel_rfl

theorem epoch_precision : admitted false r#"const epoch=new Temporal.Instant(42n);
assert.sameValue(epoch.add("PT1.0000000001S").epochNanoseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem unit_after_fraction : admitted false r#"const epoch=new Temporal.Instant(42n);
assert.sameValue(epoch.add("PT1.000000001M0S").epochNanoseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem wrong_property : admitted false r#"const epoch=new Temporal.Instant(42n);
assert.sameValue(epoch.add("PT1.000000001S").epochMilliseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem bad_new : admitted false r#"const epoch=Temporal.Instant(42n);
assert.sameValue(epoch.add("PT1.000000001S").epochNanoseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem wrong_role : admitted false r#"const epoch=new Temporal.Instant(42);
assert.sameValue(epoch.add("PT1.000000001S").epochNanoseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem unknown_receiver : admitted false r#"const epoch=new Temporal.Instant(42n);
assert.sameValue(blank.add("PT1.000000001S").epochNanoseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem result_after : admitted false r#"const epoch=new Temporal.Instant(42n); result();
assert.sameValue(epoch.add("PT1.000000001S").epochNanoseconds,1_000_000_043n,"clock");"# = false := by kernel_rfl

theorem wrong_zone : admitted false r#"const epoch = new Temporal.ZonedDateTime(0n,"Europe/Paris");
const result=epoch.subtract("PT1.125M");
assert.sameValue(result.epochNanoseconds,-67_500_000_000n,"before epoch");"# = false := by kernel_rfl

theorem previous_result : admitted false r#"const epoch = new Temporal.ZonedDateTime(0n,"UTC");
const result=epoch.subtract("PT1.125M");
assert.sameValue(epoch.epochNanoseconds,-67_500_000_000n,"before epoch");"# = false := by kernel_rfl

theorem shadow : admitted false r#"const epoch = new Temporal.ZonedDateTime(0n,"UTC");
const epoch=epoch.subtract("PT1.125M");
assert.sameValue(result.epochNanoseconds,-67_500_000_000n,"before epoch");"# = false := by kernel_rfl

theorem sign : admitted false r#"const expectedA=new Temporal.Duration(0,0,0,0,0,-3,-30);
const resultL=Temporal.Duration.compare("PT3.5M",expectedA);
assert.sameValue(resultL,0,"left");
assert.sameValue(Temporal.Duration.compare(expectedA,"-PT3.5M"),0,"right");"# = false := by kernel_rfl

theorem compare_negative_zero : admitted false r#"const expectedA=new Temporal.Duration(0,0,0,0,0,-3,-30);
const resultL=Temporal.Duration.compare("-PT3.5M",expectedA);
assert.sameValue(resultL,-0,"left");
assert.sameValue(Temporal.Duration.compare(expectedA,"-PT3.5M"),0,"right");"# = false := by kernel_rfl

theorem redundant : admitted true r#"const result=Temporal.Duration.from("P4Y1D"+"T7H7H90M24.000000001S");
TemporalHelpers.assertDuration(result,4,0,0,1,7,90,24,0,0,1,"fields");"# = false := by kernel_rfl

theorem missing_date : admitted true r#"const result=Temporal.Duration.from("P4Y1DT"+"T7H90M24.000000001S");
TemporalHelpers.assertDuration(result,4,0,0,1,7,90,24,0,0,1,"fields");"# = false := by kernel_rfl

theorem raw_nanosecond : admitted true r#"const result=Temporal.Duration.from("P4Y1D"+"T7H90M24.000000001S");
TemporalHelpers.assertDuration(result,4,0,0,1,7,90,24,0,0,0,"fields");"# = false := by kernel_rfl

theorem raw_binding : admitted true r#"const result=Temporal.Duration.from("P4Y1D"+"T7H90M24.000000001S");
TemporalHelpers.assertDuration(resultA,4,0,0,1,7,90,24,0,0,1,"fields");"# = false := by kernel_rfl

theorem day_wrong : admitted true r#"const blank=new Temporal.Duration();
TemporalHelpers.assertDuration(blank.add("PT25.5H"),0,0,0,0,1,30,0,0,0,0,"hours");"# = false := by kernel_rfl

theorem helper_missing : admitted true r#"const blank=new Temporal.Duration();
TemporalHelpers.assertPlainTime(blank.add("PT25.5H"),0,0,0,0,25,30,0,0,0,0,"hours");"# = false := by kernel_rfl

theorem wrong_balance : admitted true r#"const blank=new Temporal.Duration();
const result=blank.subtract("PT1500.025M");
TemporalHelpers.assertDuration(result,0,0,0,0,0,-1500,0,-1500,0,0,"minutes");"# = false := by kernel_rfl

theorem wrong_time : admitted true r#"const midnight=new Temporal.PlainTime();
TemporalHelpers.assertPlainTime(midnight.add("-PT25.5H"),23,30,0,0,0,0,"wrapped");"# = false := by kernel_rfl

theorem leap : admitted true r#"const instance = new Temporal.PlainDate(2000,3,1);
TemporalHelpers.assertPlainDate(instance.subtract("PT24.55H"),2001,2,"M02",28,"yesterday");"# = false := by kernel_rfl

theorem date_expected : admitted true r#"const datetime=new Temporal.PlainDateTime(2000,3,1);
TemporalHelpers.assertPlainDateTime(datetime.add("-PT0.125H"),2000,2,"M03",29,23,52,30,0,0,0,"before");"# = false := by kernel_rfl

theorem missing_string : admitted true r#"const datetime=new Temporal.PlainDateTime(2000,3,1);
TemporalHelpers.assertPlainDateTime(datetime.add("-PT0.125H"),2000,2,"M02",29,23,52,30,0,0,0);"# = false := by kernel_rfl

theorem trailing : admitted true r#"const instance = new Temporal.PlainDate(2001,3,1);
TemporalHelpers.assertPlainDate(instance.subtract("PT24.55H"),2001,2,"M02",28,"yesterday"); false;"# = false := by kernel_rfl

theorem double_declare : admitted false r#"const epoch = new Temporal.ZonedDateTime(0n,"UTC");
const result=epoch.subtract("PT1.125M");
assert.sameValue(result.epochNanoseconds,-67_500_000_000n,"before epoch");
const epoch = new Temporal.ZonedDateTime(0n,"UTC");
const result=epoch.subtract("PT1.125M");
assert.sameValue(result.epochNanoseconds,-67_500_000_000n,"before epoch");"# = false := by kernel_rfl

theorem no_helper : admitted false r#"const result=Temporal.Duration.from("P4Y1D"+"T7H90M24.000000001S");
TemporalHelpers.assertDuration(result,4,0,0,1,7,90,24,0,0,1,"fields");"# = false := by kernel_rfl

theorem wrong_helper : admitted true r#"const expectedA=new Temporal.Duration(0,0,0,0,0,-3,-30);
const resultL=Temporal.Duration.compare("-PT3.5M",expectedA);
assert.sameValue(resultL,0,"left");
assert.sameValue(Temporal.Duration.compare(expectedA,"-PT3.5M"),0,"right");"# = false := by kernel_rfl

theorem empty_test : admitted true r#"const blank=new Temporal.Duration();"# = false := by kernel_rfl

end JsProof.Test262.TemporalDurationString.Checks

#print axioms JsProof.Objects.Temporal.DurationTime.divide_exact
#print axioms JsProof.Objects.Temporal.DurationTime.balance_exact
#print axioms JsProof.Objects.Temporal.DurationTime.summed
#print axioms JsProof.Objects.Temporal.DurationTime.Sum.unique
#print axioms JsProof.Objects.Temporal.DurationTime.shifted
#print axioms JsProof.Objects.Temporal.DurationTime.Shift.family
#print axioms JsProof.Objects.Temporal.DurationTime.Shift.valid
#print axioms JsProof.Test262.TemporalDurationString.Stored.keep
#print axioms JsProof.Test262.TemporalDurationString.Stored.ready
#print axioms JsProof.Test262.TemporalDurationString.stored
#print axioms JsProof.Test262.TemporalDurationString.Locals.keep
#print axioms JsProof.Test262.TemporalDurationString.Locals.bind
#print axioms JsProof.Test262.TemporalDurationString.Locals.reserve_result
#print axioms JsProof.Test262.TemporalDurationString.allocate
#print axioms JsProof.Test262.TemporalDurationString.make_duration
#print axioms JsProof.Test262.TemporalDurationString.Ambient.keep
#print axioms JsProof.Test262.TemporalDurationString.Example.method
#print axioms JsProof.Test262.TemporalDurationString.Example.ambient
#print axioms JsProof.Test262.TemporalDurationString.read_epoch
#print axioms JsProof.Test262.TemporalDurationString.observed
#print axioms JsProof.Test262.TemporalDurationString.compared
#print axioms JsProof.Test262.TemporalDurationString.invoke
#print axioms JsProof.Test262.TemporalDurationString.answer
#print axioms JsProof.Test262.TemporalDurationString.runs
#print axioms JsProof.Test262.TemporalDurationString.verified
#print axioms JsProof.Test262.TemporalDurationString.pass
#print axioms JsProof.Test262.TemporalDurationString.execution
#print axioms JsProof.Test262.TemporalDurationString.Checks.elapsed
#print axioms JsProof.Test262.TemporalDurationString.Checks.zoned
#print axioms JsProof.Test262.TemporalDurationString.Checks.compare
#print axioms JsProof.Test262.TemporalDurationString.Checks.raw
#print axioms JsProof.Test262.TemporalDurationString.Checks.large_hours
#print axioms JsProof.Test262.TemporalDurationString.Checks.large_minutes
#print axioms JsProof.Test262.TemporalDurationString.Checks.time
#print axioms JsProof.Test262.TemporalDurationString.Checks.date
#print axioms JsProof.Test262.TemporalDurationString.Checks.stamp
#print axioms JsProof.Test262.TemporalDurationString.Checks.minute_twice
#print axioms JsProof.Test262.TemporalDurationString.Checks.epoch_offset
#print axioms JsProof.Test262.TemporalDurationString.Checks.epoch_precision
#print axioms JsProof.Test262.TemporalDurationString.Checks.unit_after_fraction
#print axioms JsProof.Test262.TemporalDurationString.Checks.wrong_property
#print axioms JsProof.Test262.TemporalDurationString.Checks.bad_new
#print axioms JsProof.Test262.TemporalDurationString.Checks.wrong_role
#print axioms JsProof.Test262.TemporalDurationString.Checks.unknown_receiver
#print axioms JsProof.Test262.TemporalDurationString.Checks.result_after
#print axioms JsProof.Test262.TemporalDurationString.Checks.wrong_zone
#print axioms JsProof.Test262.TemporalDurationString.Checks.previous_result
#print axioms JsProof.Test262.TemporalDurationString.Checks.shadow
#print axioms JsProof.Test262.TemporalDurationString.Checks.sign
#print axioms JsProof.Test262.TemporalDurationString.Checks.compare_negative_zero
#print axioms JsProof.Test262.TemporalDurationString.Checks.redundant
#print axioms JsProof.Test262.TemporalDurationString.Checks.missing_date
#print axioms JsProof.Test262.TemporalDurationString.Checks.raw_nanosecond
#print axioms JsProof.Test262.TemporalDurationString.Checks.raw_binding
#print axioms JsProof.Test262.TemporalDurationString.Checks.day_wrong
#print axioms JsProof.Test262.TemporalDurationString.Checks.helper_missing
#print axioms JsProof.Test262.TemporalDurationString.Checks.wrong_balance
#print axioms JsProof.Test262.TemporalDurationString.Checks.wrong_time
#print axioms JsProof.Test262.TemporalDurationString.Checks.leap
#print axioms JsProof.Test262.TemporalDurationString.Checks.date_expected
#print axioms JsProof.Test262.TemporalDurationString.Checks.missing_string
#print axioms JsProof.Test262.TemporalDurationString.Checks.trailing
#print axioms JsProof.Test262.TemporalDurationString.Checks.double_declare
#print axioms JsProof.Test262.TemporalDurationString.Checks.no_helper
#print axioms JsProof.Test262.TemporalDurationString.Checks.wrong_helper
#print axioms JsProof.Test262.TemporalDurationString.Checks.empty_test
