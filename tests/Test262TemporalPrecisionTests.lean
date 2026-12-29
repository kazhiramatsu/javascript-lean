import Test262TemporalPrecision
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 34000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalPrecision.Tests

def accept (helper : Bool) (s : String) := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return check helper p

theorem case_zero_description : accept true
    "TemporalHelpers.assertDuration(new Temporal.PlainTime(6).until(new Temporal.PlainTime(7)),0,0,0,0,1,0,0,0,0,0,0,'extra');" = true := by kernel_rfl

theorem case_side_effecting_extra : accept true
    "TemporalHelpers.assertDuration(new Temporal.PlainTime(6).until(new Temporal.PlainTime(7)),0,0,0,0,1,0,0,0,0,0,0,f());" = false := by kernel_rfl

theorem case_wrong_before_extra : accept true
    "TemporalHelpers.assertDuration(new Temporal.PlainTime(6).until(new Temporal.PlainTime(7)),0,0,0,0,2,0,0,0,0,0,0,'extra');" = false := by kernel_rfl

theorem case_blank_date : accept true
    "const d1=new Temporal.PlainDate(2024,2,28);const d2=new Temporal.PlainDate(2024,2,28);const result=d1.since(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_blank_zoned : accept true
    "const d1=new Temporal.ZonedDateTime(981n,\"UTC\");const d2=new Temporal.ZonedDateTime(981n,\"UTC\");const result=d1.until(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_blank_year_month : accept true
    "const d1=new Temporal.PlainYearMonth(2027,2);const d2=new Temporal.PlainYearMonth(2027,2);const result=d1.since(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_blank_nanoseconds : accept true
    "const d1=new Temporal.Instant(77n);const d2=new Temporal.Instant(77n);const result=d1.since(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_blank_time : accept true
    "const d1=new Temporal.PlainTime(7,2);const d2=new Temporal.PlainTime(7,2);const result=d1.since(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_blank_time_date : accept true
    "const d1=new Temporal.PlainDateTime(2002,1,1,7,2);const d2=new Temporal.PlainDateTime(2002,1,1,7,2);const result=d1.since(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_blank_wrong : accept true
    "const d1=new Temporal.PlainTime(1,2);const d2=new Temporal.PlainTime(1,2);const result=d1.since(d2);TemporalHelpers.assertDuration(result,0,0,0,0,0,1,0,0,0,0,'fields');" = false := by kernel_rfl

theorem case_days : accept true
    "const earlier = Temporal.PlainDate.from('2024-02-01');const later=Temporal.PlainDate.from('2024-03-01');TemporalHelpers.assertDuration(later.since(earlier),0,0,0,29,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_bad_date : accept true
    "const earlier = Temporal.PlainDate.from('2023-02-29');const later=Temporal.PlainDate.from('2023-03-01');TemporalHelpers.assertDuration(later.since(earlier),0,0,0,1,0,0,0,0,0,0,'fields');" = false := by kernel_rfl

theorem case_reject_suffix : accept true
    "const earlier = Temporal.PlainDate.from('2023-02-27X');const later=Temporal.PlainDate.from('2023-03-01');TemporalHelpers.assertDuration(later.since(earlier),0,0,0,2,0,0,0,0,0,0,'fields');" = false := by kernel_rfl

theorem case_inline_both : accept true
    "TemporalHelpers.assertDuration(new Temporal.PlainTime(4,15).since(new Temporal.PlainTime(5,30)),0,0,0,0,-1,-15,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_unchanged : accept true
    "TemporalHelpers.assertDuration(new Temporal.PlainTime(4,15).until(new Temporal.PlainTime(5,30)),0,0,0,0,-1,-15,0,0,0,0,'fields');" = false := by kernel_rfl

theorem case_steps : accept true
    "const earlier = new Temporal.PlainTime(1);const later=new Temporal.PlainTime(3,39);TemporalHelpers.assertDuration(later.since(earlier, {smallestUnit:\"minutes\",roundingIncrement:15}),0,0,0,0,2,30,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_tiny : accept true
    "const earlier = new Temporal.PlainTime(1,2,3,4,5,6);const later=new Temporal.PlainTime(1,2,3,4,5,99);TemporalHelpers.assertDuration(later.since(earlier, {smallestUnit:\"nanoseconds\",roundingIncrement:25}),0,0,0,0,0,0,0,0,0,75,'fields');" = true := by kernel_rfl

theorem case_boundary : accept true
    "const earlier = new Temporal.PlainDateTime(2014,6,1,9);const later=new Temporal.PlainDateTime(2015,6,1,10);TemporalHelpers.assertDuration(later.since(earlier, {smallestUnit:\"years\", roundingMode:\"halfExpand\"}),1,0,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_omitted : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier),0,0,0,0,0,0,0,0,0,27,'fields');" = true := by kernel_rfl

theorem case_explicit : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {largestUnit:undefined}),0,0,0,0,0,0,0,0,0,27,'fields');" = true := by kernel_rfl

theorem case_missing : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, undefined),0,0,0,0,0,0,0,0,0,27,'fields');" = true := by kernel_rfl

theorem case_arrow : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, () => {}),0,0,0,0,0,0,0,0,0,27,'fields');" = true := by kernel_rfl

theorem case_empty : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {}),0,0,0,0,0,0,0,0,0,27,'fields');" = true := by kernel_rfl

theorem case_inc : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {roundingIncrement:2.5}),0,0,0,0,0,0,0,0,0,26,'fields');" = true := by kernel_rfl

theorem case_time : accept true
    "const earlier = Temporal.PlainTime.from(\"07:10:11.012345678\");const later=Temporal.PlainTime.from(\"09:21:23.456789012\");TemporalHelpers.assertDuration(later.since(earlier, {smallestUnit:\"hour\",roundingMode:undefined}),0,0,0,0,2,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_bound : accept true
    "const earlier = new Temporal.PlainDate(2004, 1, 1);const later=new Temporal.PlainDate(2004,7,1);TemporalHelpers.assertDuration(later.since(earlier, {smallestUnit:\"days\",roundingMode:\"expand\",roundingIncrement:1e9 + 0.5}),0,0,0,1000000000,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_zoned : accept true
    "const earlier = new Temporal.ZonedDateTime(0n,\"UTC\");const later=new Temporal.ZonedDateTime(3_600_000_000_055n,\"UTC\");TemporalHelpers.assertDuration(later.since(earlier, () => {}),0,0,0,0,1,0,0,0,0,55,'fields');" = true := by kernel_rfl

theorem case_months : accept true
    "const earlier = new Temporal.PlainYearMonth(2024,3);const later=new Temporal.PlainYearMonth(2024,10);TemporalHelpers.assertDuration(later.since(earlier, {roundingMode:\"trunc\",roundingIncrement:2.5}),0,6,0,0,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_until : accept true
    "const earlier = new Temporal.PlainDateTime(2025,2,1);const later=new Temporal.PlainDateTime(2025,3,1);TemporalHelpers.assertDuration(later.until(earlier, {roundingIncrement:undefined}),0,0,0,-28,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_getter : accept false
    "const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);assert.sameValue(result.nanoseconds,27,'ns');" = true := by kernel_rfl

theorem case_inline : accept true
    "const instance=new Temporal.PlainDate(2004, 1, 1);const result1=instance.until(new Temporal.PlainDate(2004,7,1),() => {});TemporalHelpers.assertDuration(result1,0,0,0,182,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_first : accept true
    "const instance=new Temporal.PlainDate(2004, 1, 1);TemporalHelpers.assertDuration(instance.until(new Temporal.PlainDate(2004,7,1),{}),0,0,0,182,0,0,0,0,0,0,'fields');TemporalHelpers.assertDuration(instance.until(new Temporal.PlainDate(2004,7,1),undefined),0,0,0,182,0,0,0,0,0,0,'fields');" = true := by kernel_rfl

theorem case_wrong : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {}),0,0,0,0,0,0,0,0,0,26,'fields');" = false := by kernel_rfl

theorem case_wrong_get : accept false
    "const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);assert.sameValue(result.nanoseconds,25,'ns');" = false := by kernel_rfl

theorem case_wrong_field : accept false
    "const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);assert.sameValue(result.sign,27,'ns');" = false := by kernel_rfl

theorem case_shadow : accept false
    "const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);assert.sameValue(result.nanoseconds,27,'ns');const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);assert.sameValue(result.nanoseconds,27,'ns');" = false := by kernel_rfl

theorem case_no_get : accept false
    "const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);" = false := by kernel_rfl

theorem case_id : accept false
    "const earlier=new Temporal.Instant(0n);const later=new Temporal.Instant(27n);const result=later.since(earlier,undefined);assert.sameValue(result1.nanoseconds,27,'ns');" = false := by kernel_rfl

theorem case_wrong_helper : accept false
    "const earlier = new Temporal.PlainDate(2004, 1, 1);const later=new Temporal.PlainDate(2004,7,1);TemporalHelpers.assertDuration(later.since(earlier, {}),0,0,0,182,0,0,0,0,0,0,'fields');" = false := by kernel_rfl

theorem case_unit : accept true
    "const earlier = new Temporal.PlainDate(2004, 1, 1);const later=new Temporal.PlainDate(2004,7,1);TemporalHelpers.assertDuration(later.since(earlier, {smallestUnit:\"seconds\"}),0,0,0,182,0,0,0,0,0,0,'fields');" = false := by kernel_rfl

theorem case_invalid_inc : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {roundingIncrement:3}),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

theorem case_max : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {roundingIncrement:1000}),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

theorem case_line : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, ()\n=>{}),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

theorem case_misspelled : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {roundingIncremnt:2}),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

theorem case_mixed : accept true
    "const earlier = new Temporal.PlainDate(2004, 1, 1);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {}),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

theorem case_trailing : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {}),0,0,0,0,0,0,0,0,0,27,'fields');x;" = false := by kernel_rfl

theorem case_extra_op : accept true
    "const earlier = new Temporal.Instant(0n);const later=new Temporal.Instant(27n);TemporalHelpers.assertDuration(later.since(earlier, {}, 7),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

theorem case_wrong_utc : accept true
    "const earlier = new Temporal.ZonedDateTime(0n,\"+01:00\");const later=new Temporal.ZonedDateTime(27n,\"UTC\");TemporalHelpers.assertDuration(later.since(earlier, {}),0,0,0,0,0,0,0,0,0,27,'fields');" = false := by kernel_rfl

end JsProof.Test262.TemporalPrecision.Tests

#print axioms JsProof.Test262.TemporalPrecision.Tests.case_zero_description
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_side_effecting_extra
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_wrong_before_extra
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_date
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_zoned
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_year_month
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_nanoseconds
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_time
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_time_date
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_blank_wrong
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_days
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_bad_date
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_reject_suffix
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_inline_both
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_unchanged
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_steps
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_tiny
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_boundary
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_omitted
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_explicit
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_missing
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_arrow
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_empty
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_inc
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_time
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_bound
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_zoned
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_months
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_until
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_getter
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_inline
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_first
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_wrong
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_wrong_get
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_wrong_field
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_shadow
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_no_get
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_id
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_wrong_helper
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_unit
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_invalid_inc
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_max
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_line
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_misspelled
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_mixed
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_trailing
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_extra_op
#print axioms JsProof.Test262.TemporalPrecision.Tests.case_wrong_utc
#print axioms JsProof.Objects.Temporal.Precision.accepted
#print axioms JsProof.Objects.Temporal.Precision.since_value
#print axioms JsProof.Objects.Temporal.Precision.direct
#print axioms JsProof.Objects.Temporal.Precision.scaled
#print axioms JsProof.Objects.Temporal.Precision.Derivation.valid
#print axioms JsProof.Objects.Temporal.Precision.computed
#print axioms JsProof.Test262.TemporalPrecision.own
#print axioms JsProof.Test262.TemporalPrecision.parent
#print axioms JsProof.Test262.TemporalPrecision.Pristine.more
#print axioms JsProof.Test262.TemporalPrecision.witness
#print axioms JsProof.Test262.TemporalPrecision.visible
#print axioms JsProof.Test262.TemporalPrecision.trace
#print axioms JsProof.Test262.TemporalPrecision.explain
#print axioms JsProof.Test262.TemporalPrecision.read_options
#print axioms JsProof.Test262.TemporalPrecision.settings_bound
#print axioms JsProof.Test262.TemporalPrecision.inspected
#print axioms JsProof.Test262.TemporalPrecision.correct
#print axioms JsProof.Test262.TemporalPrecision.prepare
#print axioms JsProof.Test262.TemporalPrecision.call
#print axioms JsProof.Test262.TemporalPrecision.built
#print axioms JsProof.Test262.TemporalPrecision.Bound.more
#print axioms JsProof.Test262.TemporalPrecision.Bound.fetch
#print axioms JsProof.Test262.TemporalPrecision.runs
#print axioms JsProof.Test262.TemporalPrecision.verified
#print axioms JsProof.Test262.TemporalPrecision.realized

#print axioms JsProof.Test262.TemporalPrecision.pass
#print axioms JsProof.Test262.TemporalPrecision.certify
