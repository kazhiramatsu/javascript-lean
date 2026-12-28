import Test262TemporalRound
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalRound.Controls

private def checked (helpers : Bool) (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check helpers (← parse ts)

theorem pre_epoch_ties : checked false r#"const instance=new Temporal.Instant(-1_500n);const expected=[["microsecond",-2_000n],["millisecond",0n],];const roundingMode="halfEven";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some true := by kernel_rfl

theorem zone_day : checked false r#"const instance=new Temporal.ZonedDateTime(0n,"-01:30");const expected=[["hour",-1800000000000n],["day",5400000000000n]];const roundingMode="halfFloor";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some true := by kernel_rfl

theorem leap_next : checked true r#"const instance=new Temporal.PlainDateTime(2024,2,29,23,59,50);const expected=[["minute",[2024,3,"M03",1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expected])=>{const [y,mon,mc,d,h=0,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainDateTime(instance.round({smallestUnit,roundingMode}),y,mon,mc,d,h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some true := by kernel_rfl

theorem time_wrap : checked true r#"const instance=new Temporal.PlainTime(23,59,30);const expected=[["hour",[0]],["minute",[0]],["second",[23,59,30]]];const roundingMode="halfEven";expected.forEach(([smallestUnit,expected])=>{const [h,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainTime(instance.round({smallestUnit,roundingMode}),h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some true := by kernel_rfl

theorem negative_trunc : checked false r#"const instance=new Temporal.Instant(-1n);const expected=[["microsecond",-1_000n]];const roundingMode="trunc";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some true := by kernel_rfl

theorem towards_zero : checked false r#"const instance=new Temporal.Instant(-1n);const expected=[["microsecond",0n]];const roundingMode="trunc";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem bad_offset : checked false r#"const instance=new Temporal.ZonedDateTime(0n,"-01:30:10");const expected=[["hour",-1800000000000n],["day",5400000000000n]];const roundingMode="halfFloor";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem month_code : checked true r#"const instance=new Temporal.PlainDateTime(2024,2,29,23,59,50);const expected=[["minute",[2024,3,"M02",1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expected])=>{const [y,mon,mc,d,h=0,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainDateTime(instance.round({smallestUnit,roundingMode}),y,mon,mc,d,h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem trailing_field : checked true r#"const instance=new Temporal.PlainTime(23,59,30);const expected=[["hour",[0,0,0,0,0,0,1]],["minute",[0]],["second",[23,59,30]]];const roundingMode="halfEven";expected.forEach(([smallestUnit,expected])=>{const [h,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainTime(instance.round({smallestUnit,roundingMode}),h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem unknown_mode : checked false r#"const instance=new Temporal.Instant(-1_500n);const expected=[["microsecond",-2_000n],["millisecond",0n],];const roundingMode="HalfEven";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem typed_unit : checked false r#"const instance=new Temporal.Instant(-1_500n);const expected=[["month",-2_000n],["millisecond",0n],];const roundingMode="halfEven";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem greek_letter : checked true r#"const instance=new Temporal.PlainTime(23,59,30);const expected=[["hour",[0]],["minute",[0]],["second",[23,59,30]]];const roundingMode="halfEven";expected.forEach(([smallestUnit,expected])=>{const [h,min=0,s=0,ms=0,μs=0,ns=0]=expected;TemporalHelpers.assertPlainTime(instance.round({smallestUnit,roundingMode}),h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = none := by kernel_rfl

theorem message : checked false r#"const instance=new Temporal.Instant(-1n);const expected=[["microsecond",-1_000n]];const roundingMode="trunc";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${expected})`);});"# = none := by kernel_rfl

theorem arrow : checked true r#"const instance=new Temporal.PlainDateTime(2024,2,29,23,59,50);const expected=[["minute",[2024,3,"M03",1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expected])
=>{const [y,mon,mc,d,h=0,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainDateTime(instance.round({smallestUnit,roundingMode}),y,mon,mc,d,h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = none := by kernel_rfl

theorem extra : checked true r#"const instance=new Temporal.PlainDateTime(2024,2,29,23,59,50);const expected=[["minute",[2024,3,"M03",1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expected])=>{const [y,mon,mc,d,h=0,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainDateTime(instance.round({smallestUnit,roundingMode}),y,mon,mc,d,h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});call();"# = none := by kernel_rfl

theorem wrong_ctor : checked true r#"const instance=new Temporal.PlainDate(2024,2,29,23,59,50);const expected=[["minute",[2024,3,"M03",1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expected])=>{const [y,mon,mc,d,h=0,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainDateTime(instance.round({smallestUnit,roundingMode}),y,mon,mc,d,h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem helpers_required : checked false r#"const instance=new Temporal.PlainDateTime(2024,2,29,23,59,50);const expected=[["minute",[2024,3,"M03",1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expected])=>{const [y,mon,mc,d,h=0,min=0,s=0,ms=0,µs=0,ns=0]=expected;TemporalHelpers.assertPlainDateTime(instance.round({smallestUnit,roundingMode}),y,mon,mc,d,h,min,s,ms,µs,ns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

theorem unexpected_include : checked true r#"const instance=new Temporal.Instant(-1_500n);const expected=[["microsecond",-2_000n],["millisecond",0n],];const roundingMode="halfEven";expected.forEach(([smallestUnit,expected])=>{assert.sameValue(instance.round({smallestUnit,roundingMode}).epochNanoseconds,expected,`rounds to ${smallestUnit} (roundingMode = ${roundingMode})`);});"# = some false := by kernel_rfl

end JsProof.Test262.TemporalRound.Controls

#print axioms JsProof.Test262.TemporalRound.Args.visible
#print axioms JsProof.Test262.TemporalRound.accepted
#print axioms JsProof.Test262.TemporalRound.converted
#print axioms JsProof.Test262.TemporalRound.create
#print axioms JsProof.Test262.TemporalRound.observed
#print axioms JsProof.Test262.TemporalRound.tested
#print axioms JsProof.Test262.TemporalRound.Rows.source
#print axioms JsProof.Test262.TemporalRound.table
#print axioms JsProof.Test262.TemporalRound.entries
#print axioms JsProof.Test262.TemporalRound.settings
#print axioms JsProof.Test262.TemporalRound.call
#print axioms JsProof.Test262.TemporalRound.checked
#print axioms JsProof.Test262.TemporalRound.verified
#print axioms JsProof.Test262.TemporalRound.realized
#print axioms JsProof.Test262.TemporalRound.pass
#print axioms JsProof.Test262.TemporalRound.Controls.pre_epoch_ties
#print axioms JsProof.Test262.TemporalRound.Controls.zone_day
#print axioms JsProof.Test262.TemporalRound.Controls.leap_next
#print axioms JsProof.Test262.TemporalRound.Controls.time_wrap
#print axioms JsProof.Test262.TemporalRound.Controls.negative_trunc
#print axioms JsProof.Test262.TemporalRound.Controls.towards_zero
#print axioms JsProof.Test262.TemporalRound.Controls.bad_offset
#print axioms JsProof.Test262.TemporalRound.Controls.month_code
#print axioms JsProof.Test262.TemporalRound.Controls.trailing_field
#print axioms JsProof.Test262.TemporalRound.Controls.unknown_mode
#print axioms JsProof.Test262.TemporalRound.Controls.typed_unit
#print axioms JsProof.Test262.TemporalRound.Controls.greek_letter
#print axioms JsProof.Test262.TemporalRound.Controls.message
#print axioms JsProof.Test262.TemporalRound.Controls.arrow
#print axioms JsProof.Test262.TemporalRound.Controls.extra
#print axioms JsProof.Test262.TemporalRound.Controls.wrong_ctor
#print axioms JsProof.Test262.TemporalRound.Controls.helpers_required
#print axioms JsProof.Test262.TemporalRound.Controls.unexpected_include

#print axioms JsProof.Objects.Temporal.Rounding.readable
#print axioms JsProof.Objects.Temporal.Rounding.step_pos
#print axioms JsProof.Objects.Temporal.Rounding.rounded_iff
#print axioms JsProof.Objects.Temporal.Rounding.Chosen.unique
#print axioms JsProof.Objects.Temporal.Rounding.Chosen.neighbors
#print axioms JsProof.Objects.Temporal.Rounding.exact_multiple
#print axioms JsProof.Objects.Temporal.Rounding.idempotent
#print axioms JsProof.Objects.Temporal.Rounding.tie
#print axioms JsProof.Objects.Temporal.Rounding.closer_left
#print axioms JsProof.Objects.Temporal.Rounding.closer_right
#print axioms JsProof.Objects.Temporal.Rounding.signed_iff
#print axioms JsProof.Objects.Temporal.Rounding.signed_zero
#print axioms JsProof.Objects.Temporal.Rounding.reverse_difference
#print axioms JsProof.Objects.Temporal.Rounding.wall_iff
#print axioms JsProof.Objects.Temporal.Rounding.balanced
#print axioms JsProof.Objects.Temporal.Rounding.computed
#print axioms JsProof.Objects.Temporal.Rounding.Rounded.brand
