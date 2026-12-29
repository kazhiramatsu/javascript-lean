import Test262TemporalDurationOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationOperand.Checks

def admitted (helper : Bool) (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return check helper p

theorem copy : admitted true r#"const orig=new Temporal.Duration(1,2,3,4);
const result=Temporal.Duration.from(orig);
TemporalHelpers.assertDuration(result,1,2,3,4,0,0,0,0,0,0,"copy");
assert.notSameValue(result,orig,"fresh");"# = true := by kernel_rfl

theorem second : admitted true r#"const blank1=new Temporal.Duration(0,0,0,0,0,1);
const blank2=new Temporal.Duration(0,0,0,0,0,0,1);
const result=blank1.subtract(blank2);
TemporalHelpers.assertDuration(result,0,0,0,0,0,0,59,0,0,0,"diff");"# = true := by kernel_rfl

theorem midnight : admitted true r#"const t=new Temporal.PlainTime(3,14);
const blank=new Temporal.Duration();
const result=t.add(blank);
TemporalHelpers.assertPlainTime(result,3,14,0,0,0,0,"clock");"# = true := by kernel_rfl

theorem civil : admitted true r#"const d=new Temporal.PlainDate(2022,10,6);
const blank=new Temporal.Duration();
const result=d.subtract(blank);
TemporalHelpers.assertPlainDate(result,2022,10,"M10",6,"date");"# = true := by kernel_rfl

theorem yearmonth : admitted true r#"const ym=new Temporal.PlainYearMonth(2000,12);
const blank=new Temporal.Duration();
const result=ym.add(blank);
TemporalHelpers.assertPlainYearMonth(result,2000,12,"M12","ym");"# = true := by kernel_rfl

theorem datetime : admitted true r#"const dt=new Temporal.PlainDateTime(2000,2,1,8,30);
const blank=new Temporal.Duration();
const result=dt.subtract(blank);
TemporalHelpers.assertPlainDateTime(result,2000,2,"M02",1,8,30,0,0,0,0,"datetime");"# = true := by kernel_rfl

theorem instant : admitted false r#"const instant=new Temporal.Instant(-7n);
const blank=new Temporal.Duration();
const result=instant.add(blank);
assert.sameValue(result.epochNanoseconds,-7n,"same instant");"# = true := by kernel_rfl

theorem zoned : admitted false r#"const dt=new Temporal.ZonedDateTime(-9n,"UTC");
const blank=new Temporal.Duration();
const result=dt.subtract(blank);
assert.sameValue(result.epochNanoseconds,-9n,"same zone");"# = true := by kernel_rfl

theorem alias : admitted true r#"const orig=new Temporal.Duration(1,2,3,4);
const result=Temporal.Duration.from(orig);
TemporalHelpers.assertDuration(result,1,2,3,4,0,0,0,0,0,0,"copy");
assert.notSameValue(result,result,"fresh");"# = false := by kernel_rfl

theorem wrong_call : admitted true r#"const orig=new Temporal.Duration(1,2,3,4);
const result=Temporal.Duration.from(result);
TemporalHelpers.assertDuration(result,1,2,3,4,0,0,0,0,0,0,"copy");
assert.notSameValue(result,orig,"fresh");"# = false := by kernel_rfl

theorem unbound : admitted true r#"const orig=new Temporal.Duration(1,2,3,4);
const result=Temporal.Duration.from(orig);
TemporalHelpers.assertDuration(blank,1,2,3,4,0,0,0,0,0,0,"copy");
assert.notSameValue(result,orig,"fresh");"# = false := by kernel_rfl

theorem stale : admitted true r#"const orig=new Temporal.Duration(1,2,3,4);
const result=Temporal.Duration.from(orig);
TemporalHelpers.assertDuration(result,1,2,3,4,0,0,0,0,0,0,"copy");
assert.sameValue(result,orig,"fresh");"# = false := by kernel_rfl

theorem reused : admitted true r#"const blank1=new Temporal.Duration(0,0,0,0,0,1);
const blank1=new Temporal.Duration(0,0,0,0,0,0,1);
const result=blank1.subtract(blank2);
TemporalHelpers.assertDuration(result,0,0,0,0,0,0,59,0,0,0,"diff");"# = false := by kernel_rfl

theorem left : admitted true r#"const blank1=new Temporal.Duration(0,0,0,0,0,1);
const blank2=new Temporal.Duration(0,0,0,0,0,0,1);
const result=blank2.subtract(blank2);
TemporalHelpers.assertDuration(result,0,0,0,0,0,0,59,0,0,0,"diff");"# = false := by kernel_rfl

theorem right : admitted true r#"const blank1=new Temporal.Duration(0,0,0,0,0,1);
const blank2=new Temporal.Duration(0,0,0,0,0,0,1);
const result=blank1.subtract(blank1);
TemporalHelpers.assertDuration(result,0,0,0,0,0,0,59,0,0,0,"diff");"# = false := by kernel_rfl

theorem changed : admitted true r#"const blank1=new Temporal.Duration(0,0,0,0,0,1);
const blank2=new Temporal.Duration(0,0,0,0,0,0,1);
const result=blank1.subtract(blank2);
TemporalHelpers.assertDuration(result,0,0,0,0,0,0,58,0,0,0,"diff");"# = false := by kernel_rfl

theorem substitution : admitted true r#"const blank1=new Temporal.Duration(0,0,0,0,0,1);
const blank2=new Temporal.Duration(0,0,0,0,0,0,1);
const blank2=blank1.subtract(blank2);
TemporalHelpers.assertDuration(result,0,0,0,0,0,0,59,0,0,0,"diff");"# = false := by kernel_rfl

theorem declared_twice : admitted true r#"const t=new Temporal.PlainTime(3,14);
const t=new Temporal.Duration();
const result=t.add(blank);
TemporalHelpers.assertPlainTime(result,3,14,0,0,0,0,"clock");"# = false := by kernel_rfl

theorem bad_slot : admitted true r#"const t=new Temporal.PlainTime(3,14);
const blank=new Temporal.PlainTime();
const result=t.add(blank);
TemporalHelpers.assertPlainTime(result,3,14,0,0,0,0,"clock");"# = false := by kernel_rfl

theorem bad_month : admitted true r#"const d=new Temporal.PlainDate(2022,10,6);
const blank=new Temporal.Duration();
const result=d.subtract(blank);
TemporalHelpers.assertPlainDate(result,2022,10,"M01",6,"date");"# = false := by kernel_rfl

theorem wrong_date : admitted true r#"const d=new Temporal.PlainDate(2022,10,6);
const blank=new Temporal.Duration();
const result=d.subtract(blank);
TemporalHelpers.assertPlainDate(result,2022,10,"M10",5,"date");"# = false := by kernel_rfl

theorem suffix : admitted true r#"const d=new Temporal.PlainDate(2022,10,6);
const blank=new Temporal.Duration();
const result=d.subtract(blank);
TemporalHelpers.assertPlainDate(result,2022,10,"M10",6,"date"); false;"# = false := by kernel_rfl

theorem missing : admitted true r#"const ym=new Temporal.PlainYearMonth(2000,12);
const blank=new Temporal.Duration();
const result=ym.add(blank);
other.assertPlainYearMonth(result,2000,12,"M12","ym");"# = false := by kernel_rfl

theorem epoch_sign : admitted false r#"const instant=new Temporal.Instant(-7n);
const blank=new Temporal.Duration();
const result=instant.add(blank);
assert.sameValue(result.epochNanoseconds,7n,"same instant");"# = false := by kernel_rfl

theorem epoch_type : admitted false r#"const instant=new Temporal.Instant(-7n);
const blank=new Temporal.Duration();
const result=instant.add(blank);
assert.sameValue(result.epochNanoseconds,-7,"same instant");"# = false := by kernel_rfl

theorem bad_kind : admitted false r#"const dt=new Temporal.ZonedDateTime(-9n,"Not/UTC");
const blank=new Temporal.Duration();
const result=dt.subtract(blank);
assert.sameValue(result.epochNanoseconds,-9n,"same zone");"# = false := by kernel_rfl

theorem invalid_date : admitted true r#"const dt=new Temporal.PlainDateTime(2000,2,31,8,30);
const blank=new Temporal.Duration();
const result=dt.subtract(blank);
TemporalHelpers.assertPlainDateTime(result,2000,2,"M02",1,8,30,0,0,0,0,"datetime");"# = false := by kernel_rfl

theorem helper : admitted false r#"const orig=new Temporal.Duration(1,2,3,4);
const result=Temporal.Duration.from(orig);
TemporalHelpers.assertDuration(result,1,2,3,4,0,0,0,0,0,0,"copy");
assert.notSameValue(result,orig,"fresh");"# = false := by kernel_rfl

theorem no_helper : admitted true r#"const instant=new Temporal.Instant(-7n);
const blank=new Temporal.Duration();
const result=instant.add(blank);
assert.sameValue(result.epochNanoseconds,-7n,"same instant");"# = false := by kernel_rfl

end JsProof.Test262.TemporalDurationOperand.Checks

#print axioms JsProof.Test262.TemporalDurationOperand.duration
#print axioms JsProof.Test262.TemporalDurationOperand.disjoint
#print axioms JsProof.Test262.TemporalDurationOperand.copied
#print axioms JsProof.Test262.TemporalDurationOperand.objects_differ
#print axioms JsProof.Test262.TemporalDurationOperand.execute
#print axioms JsProof.Test262.TemporalDurationOperand.verified
#print axioms JsProof.Test262.TemporalDurationOperand.pass
#print axioms JsProof.Test262.TemporalDurationOperand.execution
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.copy
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.second
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.midnight
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.civil
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.yearmonth
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.datetime
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.instant
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.zoned
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.alias
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.wrong_call
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.unbound
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.stale
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.reused
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.left
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.right
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.changed
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.substitution
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.declared_twice
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.bad_slot
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.bad_month
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.wrong_date
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.suffix
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.missing
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.epoch_sign
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.epoch_type
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.bad_kind
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.invalid_date
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.helper
#print axioms JsProof.Test262.TemporalDurationOperand.Checks.no_helper
