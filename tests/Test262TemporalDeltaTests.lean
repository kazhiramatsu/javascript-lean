import Test262TemporalDelta
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalDelta.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem opposed : checked r#"const earlier=new Temporal.PlainTime(7,51,33);const later=new Temporal.PlainTime(9,0);const expected=[["minutes",[0,0,0,0,1,8],[0,0,0,0,-1,-9]]];const roundingMode="floor";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(later.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some true := by kernel_rfl

theorem months : checked r#"const earlier=new Temporal.PlainYearMonth(1999,11);const later=new Temporal.PlainYearMonth(2001,2);const expected=[["months",[1,3],[-1,-3]],["years",[1],[-1]]];const roundingMode="trunc";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.until(later,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(later.until(earlier,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some true := by kernel_rfl

theorem leap : checked r#"const earlier=new Temporal.PlainDate(2020,1,31);const later=new Temporal.PlainDate(2020,2,29);const expected=[["months",[0,1],[0,-1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(later.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some true := by kernel_rfl

theorem fixed : checked r#"const earlier=new Temporal.ZonedDateTime(0n,"UTC");const later=new Temporal.ZonedDateTime(2_592_000_000_000_000n,"UTC");const expected=[["months",[0,1],[0,-1]],["weeks",[0,0,4],[0,0,-4]],["hours",[0,0,0,0,720],[0,0,0,0,-720]]];const roundingMode="halfEven";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.until(later,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(later.until(earlier,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some true := by kernel_rfl

theorem rounded : checked r#"const earlier=new Temporal.Instant(-1n);const later=new Temporal.Instant(1499n);const expected=[["microseconds",[0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,-2]]];const roundingMode="halfEven";const largestUnit="hours";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.until(later,{largestUnit,smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(later.until(earlier,{largestUnit,smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some true := by kernel_rfl

theorem carry : checked r#"const earlier=new Temporal.PlainDateTime(2024,2,29,23,0);const later=new Temporal.PlainDateTime(2024,3,1,23,30);const expected=[["days",[0,0,0,2],[0,0,0,-1]]];const roundingMode="ceil";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(later.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some true := by kernel_rfl

theorem opposite : checked r#"const earlier=new Temporal.PlainTime(7,51,33);const later=new Temporal.PlainTime(9,0);const expected=[["minutes",[0,0,0,0,1,8],[0,0,0,0,-1,-8]]];const roundingMode="floor";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(later.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some false := by kernel_rfl

theorem wrongSignedZero : checked r#"const earlier=new Temporal.PlainDateTime(2024,2,29,23,0);const later=new Temporal.PlainDateTime(2024,3,1,23,30);const expected=[["days",[-0,0,0,2],[0,0,0,-1]]];const roundingMode="ceil";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(later.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = none := by kernel_rfl

theorem wrongInput : checked r#"const earlier=new Temporal.PlainDate(2020,1,32);const later=new Temporal.PlainDate(2020,2,29);const expected=[["months",[0,1],[0,-1]]];const roundingMode="halfExpand";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(later.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some false := by kernel_rfl

theorem misspelled : checked r#"const earlier=new Temporal.Instant(-1n);const later=new Temporal.Instant(1499n);const expected=[["microseconds",[0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,-2]]];const roundingMode="halfeven";const largestUnit="hours";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.until(later,{largestUnit,smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(later.until(earlier,{largestUnit,smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = some false := by kernel_rfl

theorem shadowed : checked r#"const earlier=new Temporal.ZonedDateTime(0n,"UTC");const later=new Temporal.ZonedDateTime(2_592_000_000_000_000n,"UTC");const expected=[["months",[0,1],[0,-1]],["weeks",[0,0,4],[0,0,-4]],["hours",[0,0,0,0,720],[0,0,0,0,-720]]];const roundingMode="halfEven";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,nm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.until(later,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(later.until(earlier,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = none := by kernel_rfl

theorem wrongReceiver : checked r#"const earlier=new Temporal.PlainTime(7,51,33);const later=new Temporal.PlainTime(9,0);const expected=[["minutes",[0,0,0,0,1,8],[0,0,0,0,-1,-9]]];const roundingMode="floor";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.since(earlier,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(earlier.since(later,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});"# = none := by kernel_rfl

theorem noExtra : checked r#"const earlier=new Temporal.PlainYearMonth(1999,11);const later=new Temporal.PlainYearMonth(2001,2);const expected=[["months",[1,3],[-1,-3]],["years",[1],[-1]]];const roundingMode="trunc";expected.forEach(([smallestUnit,expectedPositive,expectedNegative])=>{const [py,pm=0,pw=0,pd=0,ph=0,pmin=0,ps=0,pms=0,pµs=0,pns=0]=expectedPositive;const [ny,nm=0,nw=0,nd=0,nh=0,nmin=0,ns=0,nms=0,nµs=0,nns=0]=expectedNegative;TemporalHelpers.assertDuration(earlier.until(later,{smallestUnit,roundingMode}),py,pm,pw,pd,ph,pmin,ps,pms,pµs,pns,`rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)`);TemporalHelpers.assertDuration(later.until(earlier,{smallestUnit,roundingMode}),ny,nm,nw,nd,nh,nmin,ns,nms,nµs,nns,`rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)`);});a();"# = none := by kernel_rfl

end JsProof.Test262.TemporalDelta.Controls

#print axioms JsProof.Test262.TemporalDelta.correct
#print axioms JsProof.Test262.TemporalDelta.Correct.observes
#print axioms JsProof.Test262.TemporalDelta.Pair.flip
#print axioms JsProof.Test262.TemporalDelta.Pair.more
#print axioms JsProof.Test262.TemporalDelta.call
#print axioms JsProof.Test262.TemporalDelta.entries
#print axioms JsProof.Test262.TemporalDelta.two
#print axioms JsProof.Test262.TemporalDelta.iterate
#print axioms JsProof.Test262.TemporalDelta.checked
#print axioms JsProof.Test262.TemporalDelta.verified
#print axioms JsProof.Test262.TemporalDelta.realized
#print axioms JsProof.Test262.TemporalDelta.pass
#print axioms JsProof.Test262.TemporalDelta.Controls.opposed
#print axioms JsProof.Test262.TemporalDelta.Controls.months
#print axioms JsProof.Test262.TemporalDelta.Controls.leap
#print axioms JsProof.Test262.TemporalDelta.Controls.fixed
#print axioms JsProof.Test262.TemporalDelta.Controls.rounded
#print axioms JsProof.Test262.TemporalDelta.Controls.carry
#print axioms JsProof.Test262.TemporalDelta.Controls.opposite
#print axioms JsProof.Test262.TemporalDelta.Controls.wrongSignedZero
#print axioms JsProof.Test262.TemporalDelta.Controls.wrongInput
#print axioms JsProof.Test262.TemporalDelta.Controls.misspelled
#print axioms JsProof.Test262.TemporalDelta.Controls.shadowed
#print axioms JsProof.Test262.TemporalDelta.Controls.wrongReceiver
#print axioms JsProof.Test262.TemporalDelta.Controls.noExtra

#print axioms JsProof.Objects.Temporal.Rounding.utc_exact
#print axioms JsProof.Objects.Temporal.Rounding.suitable_shift
#print axioms JsProof.Objects.Temporal.Rounding.window_found
#print axioms JsProof.Objects.Temporal.Rounding.relative
#print axioms JsProof.Objects.Temporal.Rounding.Relative.endpoint
#print axioms JsProof.Objects.Temporal.Rounding.positive
#print axioms JsProof.Objects.Temporal.Rounding.quantified
#print axioms JsProof.Objects.Temporal.Rounding.amount
#print axioms JsProof.Objects.Temporal.Rounding.since_exact
#print axioms JsProof.Objects.Temporal.Rounding.displayed
#print axioms JsProof.Objects.Temporal.Rounding.Display.unique
#print axioms JsProof.Objects.Temporal.Rounding.differs
