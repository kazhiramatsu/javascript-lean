import Test262TemporalOffset
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalOffset.Controls
private def accepted (p : Program) := check p.expected.usesHelper p

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return accepted (← parse ts)

theorem twoLoops : checked r#"const validStrings=["1970-01-01T00+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = some true := by kernel_rfl

theorem property : checked r#"const validStrings=["2000-05-02T00+01:30"];for(const arg of validStrings){const result=Temporal.PlainDate.from(arg);TemporalHelpers.assertPlainDate(result,2000,5,"M05",2,"date");}const invalidStrings=["2000-05-02+00:00"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"expected");}"# = some true := by kernel_rfl

theorem existing : checked r#"const instance=new Temporal.PlainDate(2000,5,2);const validStrings=["2000-05-02T00+01:30"];for(const arg of validStrings){const result=instance.equals(arg);assert.sameValue(result,true,"equal");}const invalidStrings=["2000-05-02+00:00"];for(const arg of invalidStrings){assert.throws(RangeError,()=>instance.equals(arg),"expected");}"# = some true := by kernel_rfl

theorem declared : checked r#"const validStrings=["1970-01-01T00+00"];for(const arg of validStrings){const result=Temporal.Instant.compare(arg,arg);assert.sameValue(result,0,"zero");}const invalidStrings=["1970-01-01+00"];const epoch=new Temporal.Instant(0n);for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.compare(arg,epoch),"expected");assert.throws(RangeError,()=>Temporal.Instant.compare(epoch,arg),"other");}"# = some true := by kernel_rfl

theorem md : checked r#"const validStrings=["--05-02"];for(const arg of validStrings){const result=Temporal.PlainMonthDay.from(arg);TemporalHelpers.assertPlainMonthDay(result,"M05",2,"md");}const invalidStrings=["--05-02+01:00","05-02Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg),"expected");}"# = some true := by kernel_rfl

theorem ym : checked r#"const validStrings=["2000-05"];for(const arg of validStrings){const result=Temporal.PlainYearMonth.from(arg);TemporalHelpers.assertPlainYearMonth(result,2000,5,"M05","ym");}const invalidStrings=["2000-05+01:00","2000-05[u-ca=gregory]"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg),"expected");}"# = some true := by kernel_rfl

theorem wrongEpoch : checked r#"const validStrings=["1970-01-01T00+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,2n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = some false := by kernel_rfl

theorem notInvalid : checked r#"const validStrings=["1970-01-01T00+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01T00Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = some false := by kernel_rfl

theorem notValid : checked r#"const validStrings=["1970-01-01+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = some false := by kernel_rfl

theorem empty : checked r#"const validStrings=["1970-01-01T00+00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=[];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = some false := by kernel_rfl

theorem noExamples : checked r#"const validStrings=[];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = some false := by kernel_rfl

theorem shadow : checked r#"const validStrings=["1970-01-01T00+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01Z"];for(const arg of validStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}"# = none := by kernel_rfl

theorem badTemplate : checked r#"const validStrings=["1970-01-01T00+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),`${description}`);}"# = none := by kernel_rfl

theorem different : checked r#"const validStrings=["1970-01-01T00+00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),"expected");}"# = none := by kernel_rfl

theorem tail : checked r#"const validStrings=["1970-01-01T00+00","1970-01-01T01:00+01:00"];for(const arg of validStrings){const result=Temporal.Instant.from(arg);assert.sameValue(result.epochNanoseconds,0n,"epoch");}const invalidStrings=["1970-01-01+00","1970-01-01Z"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),"expected");}never();"# = none := by kernel_rfl

end JsProof.Test262.TemporalOffset.Controls

#print axioms JsProof.Objects.Temporal.ISO.missing_time
#print axioms JsProof.Objects.Temporal.ISO.short_calendar
#print axioms JsProof.Test262.TemporalOffset.checked
#print axioms JsProof.Test262.TemporalOffset.walk
#print axioms JsProof.Test262.TemporalOffset.literal
#print axioms JsProof.Test262.TemporalOffset.early
#print axioms JsProof.Test262.TemporalOffset.between
#print axioms JsProof.Test262.TemporalOffset.late
#print axioms JsProof.Test262.TemporalOffset.verified
#print axioms JsProof.Test262.TemporalOffset.realized
#print axioms JsProof.Test262.TemporalOffset.pass
#print axioms JsProof.Test262.TemporalOffset.Controls.twoLoops
#print axioms JsProof.Test262.TemporalOffset.Controls.property
#print axioms JsProof.Test262.TemporalOffset.Controls.existing
#print axioms JsProof.Test262.TemporalOffset.Controls.declared
#print axioms JsProof.Test262.TemporalOffset.Controls.md
#print axioms JsProof.Test262.TemporalOffset.Controls.ym
#print axioms JsProof.Test262.TemporalOffset.Controls.wrongEpoch
#print axioms JsProof.Test262.TemporalOffset.Controls.notInvalid
#print axioms JsProof.Test262.TemporalOffset.Controls.notValid
#print axioms JsProof.Test262.TemporalOffset.Controls.empty
#print axioms JsProof.Test262.TemporalOffset.Controls.noExamples
#print axioms JsProof.Test262.TemporalOffset.Controls.shadow
#print axioms JsProof.Test262.TemporalOffset.Controls.badTemplate
#print axioms JsProof.Test262.TemporalOffset.Controls.different
#print axioms JsProof.Test262.TemporalOffset.Controls.tail
