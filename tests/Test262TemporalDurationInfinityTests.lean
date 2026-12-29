import Test262TemporalDurationInfinity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationInfinity.Checks

def admitted (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return check p

theorem from_fields : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = true := by kernel_rfl

theorem elapsed : admitted r#"const fields=['minutes','nanoseconds'];const instance=Temporal.Instant.fromEpochMilliseconds(10_000);fields.forEach((field)=>{assert.throws(RangeError,()=>instance.add({[field]:-Infinity}));});let calls=0;const obj={valueOf(){calls++;return -Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.add({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = true := by kernel_rfl

theorem with_some : admitted r#"const fields=['years'];const instance=new Temporal.Duration(2);fields.forEach((field)=>{assert.throws(RangeError,()=>instance.with({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.with({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = true := by kernel_rfl

theorem ym : admitted r#"const overflows=['constrain','reject'];const fields=['years','weeks'];const instance=Temporal.PlainYearMonth.from({month:7,year:2011});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.subtract({[field]:Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.subtract({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = true := by kernel_rfl

theorem date : admitted r#"const overflows=['constrain','reject'];const fields=['months'];const instance=Temporal.PlainDate.from({month:11,year:1989,day:7});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.add({[field]:-Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return -Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.add({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = true := by kernel_rfl

theorem date_time : admitted r#"const overflows=['constrain','reject'];const fields=['minutes'];const instance=Temporal.PlainDateTime.from({year:1999,month:2,day:1,millisecond:2,minute:13});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.subtract({[field]:Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.subtract({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = true := by kernel_rfl

theorem time : admitted r#"const overflows=['constrain','reject'];const fields=['nanoseconds'];const instance=Temporal.PlainTime.from({minute:9});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.add({[field]:Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.add({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = true := by kernel_rfl

theorem wrong_sign : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return -Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem extra_call : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem wrong_reset : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return Infinity;}};fields.forEach((field)=>{calls=1;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem newline_before_update : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls/*
*/++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem newline_after_return : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return
Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem zero_limit : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,0,'counter');});"# = false := by kernel_rfl

theorem mismatched_method : admitted r#"const overflows=['constrain','reject'];const fields=['years','weeks'];const instance=Temporal.PlainYearMonth.from({month:7,year:2011});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.add({[field]:Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.subtract({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = false := by kernel_rfl

theorem unknown_field : admitted r#"const fields=['month','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem hidden_tail : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={valueOf(){calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});discard();"# = false := by kernel_rfl

theorem invalid_record : admitted r#"const overflows=['constrain','reject'];const fields=['years','weeks'];const instance=Temporal.PlainYearMonth.from({month:13,year:2011});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.subtract({[field]:Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.subtract({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = false := by kernel_rfl

theorem missing_year : admitted r#"const overflows=['constrain','reject'];const fields=['years','weeks'];const instance=Temporal.PlainYearMonth.from({month:7});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.subtract({[field]:Infinity},{overflow}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.subtract({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = false := by kernel_rfl

theorem invalid_separator : admitted r#"const fields=['minutes','nanoseconds'];const instance=Temporal.Instant.fromEpochMilliseconds(10__000);fields.forEach((field)=>{assert.throws(RangeError,()=>instance.add({[field]:-Infinity}));});let calls=0;const obj={valueOf(){calls++;return -Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.add({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem different_hook : admitted r#"const fields=['months','weeks'];fields.forEach((field)=>{assert.throws(RangeError,()=>Temporal.Duration.from({[field]:Infinity}));});let calls=0;const obj={toString(){calls++;return Infinity;}};fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>Temporal.Duration.from({[field]:obj}));assert.sameValue(calls,1,'counter');});"# = false := by kernel_rfl

theorem mutated_overflow : admitted r#"const overflows=['constrain','reject'];const fields=['years','weeks'];const instance=Temporal.PlainYearMonth.from({month:7,year:2011});overflows.forEach((overflow)=>{fields.forEach((field)=>{assert.throws(RangeError,()=>instance.subtract({[field]:Infinity},{other}));});});let calls=0;const obj={valueOf(){calls++;return Infinity;}};overflows.forEach((overflow)=>{fields.forEach((field)=>{calls=0;assert.throws(RangeError,()=>instance.subtract({[field]:obj},{overflow}));assert.sameValue(calls,1,'counter');});});"# = false := by kernel_rfl

end JsProof.Test262.TemporalDurationInfinity.Checks

#print axioms JsProof.Test262.NumberCounter.increment_initial
#print axioms JsProof.Test262.NumberCounter.Ready.preserved
#print axioms JsProof.Test262.NumberCounter.installed
#print axioms JsProof.Test262.NumberCounter.missing
#print axioms JsProof.Test262.NumberCounter.method
#print axioms JsProof.Test262.NumberCounter.converts
#print axioms JsProof.Test262.NumberCounter.one
#print axioms JsProof.Test262.NumberCounter.unique
#print axioms JsProof.Test262.TemporalDurationInfinity.prepare
#print axioms JsProof.Test262.TemporalDurationInfinity.epoch_payload
#print axioms JsProof.Test262.TemporalDurationInfinity.checked
#print axioms JsProof.Test262.TemporalDurationInfinity.nonintegral
#print axioms JsProof.Test262.TemporalDurationInfinity.cutoff
#print axioms JsProof.Test262.TemporalDurationInfinity.Prepared.later
#print axioms JsProof.Test262.TemporalDurationInfinity.Converted.exact
#print axioms JsProof.Test262.TemporalDurationInfinity.convert
#print axioms JsProof.Test262.TemporalDurationInfinity.produce
#print axioms JsProof.Test262.TemporalDurationInfinity.relabel
#print axioms JsProof.Test262.TemporalDurationInfinity.caught_scope
#print axioms JsProof.Test262.TemporalDurationInfinity.Rejects.result
#print axioms JsProof.Test262.TemporalDurationInfinity.attempt
#print axioms JsProof.Test262.TemporalDurationInfinity.reuse
#print axioms JsProof.Test262.TemporalDurationInfinity.Kept.later
#print axioms JsProof.Test262.TemporalDurationInfinity.initOptions
#print axioms JsProof.Test262.TemporalDurationInfinity.ArraysReady.later
#print axioms JsProof.Test262.TemporalDurationInfinity.arrays
#print axioms JsProof.Test262.TemporalDurationInfinity.fields
#print axioms JsProof.Test262.TemporalDurationInfinity.sweep
#print axioms JsProof.Test262.TemporalDurationInfinity.verified
#print axioms JsProof.Test262.TemporalDurationInfinity.realized
#print axioms JsProof.Test262.TemporalDurationInfinity.pass
#print axioms JsProof.Test262.TemporalDurationInfinity.execution
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.from_fields
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.elapsed
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.with_some
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.ym
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.date
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.date_time
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.time
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.wrong_sign
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.extra_call
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.wrong_reset
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.newline_before_update
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.newline_after_return
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.zero_limit
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.mismatched_method
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.unknown_field
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.hidden_tail
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.invalid_record
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.missing_year
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.invalid_separator
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.different_hook
#print axioms JsProof.Test262.TemporalDurationInfinity.Checks.mutated_overflow
