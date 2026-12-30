import Test262TemporalRejectStrings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRejectStrings.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const invalidStrings=['2014-02-29'];const other=new Temporal.PlainDate(2014,1,1);for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.compare(arg,other));assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,arg));}" = true := by kernel_rfl
example : accepts "const invalidStrings=['1959-04-31T16:44[UTC]'];invalidStrings.forEach((s)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(s),`invalid date-time string (${s})`);});" = true := by kernel_rfl
example : accepts "const invalidStrings=['1959-04-30T16:44[UTC]'];invalidStrings.forEach((s)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(s),`invalid date-time string (${s})`);});" = false := by kernel_rfl
example : accepts "const invalidStrings=['1959-04-31T16:44[UTC]'];invalidStrings.forEach((s)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(s),`invalid date-time string (${x})`);});" = false := by kernel_rfl
example : accepts "const invalidStrings=['2014-02-29'];const other=new Temporal.PlainDate(2014,0,1);for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.compare(arg,other));assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,arg));}" = false := by kernel_rfl
example : accepts "const invalidStrings=['2014-02-29'];const other=new Temporal.PlainDate(2014,1,1);for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.compare(arg,other));assert.throws(RangeError,()=>Temporal.PlainDate.compare(other,other));}" = false := by kernel_rfl
example : accepts "const invalidStrings=['2014-02-29'];const other=new Temporal.PlainDate(2014,1,1);for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.compare(arg,other));assert.throws(RangeError,()=>Temporal.PlainDate.equals(other,arg));}" = false := by kernel_rfl
example : accepts "const invalidStrings=['1959-04-31T16:44[UTC]'];invalidStrings.forEach((s)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(s),`invalid date-time string (${s})`);});throw 0;" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"1900-02-29\",\"19990229\",\"200212-05\",\"19870116[u-ca=foo-unlisted]\",\"1976-08-04T22:17Z\",\"1988-03-03[1bad]\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}" = true := by kernel_rfl
example : accepts "const invalidStrings=[\"2005-04-17T02:05\",\"+602000-02-02T03:33:00-04:00\",\"20150803T11:00+00:4900\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),`bad ${arg}`);}" = true := by kernel_rfl
example : accepts "const invalidStrings=[\"12:3622\",\"T27:15\",\"01:10+24:00\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainTime.from(arg),`bad ${arg}`);}" = true := by kernel_rfl
example : accepts "const invalidStrings=[\"2005-1109T12:01\",\"1996-02-29T22:1060\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDateTime.from(arg),`bad ${arg}`);}" = true := by kernel_rfl
example : accepts "const invalidStrings=[\"1997-04[u-ca=buddhist]\",\"199700\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg),`bad ${arg}`);}" = true := by kernel_rfl
example : accepts "const invalidStrings=[];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"1776-04-05\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`bad ${x}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"03\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainTime.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"T034406,0009\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainTime.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"23:59:60\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainTime.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"20000229\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"+0019870509t0904-04:00\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDateTime.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"19991007T11+01\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"2012-12-21T00:00Z[u-ca=unavailable]\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.Instant.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"--0229\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"198911\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainYearMonth.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"1962-01-01[UTC][u-ca=gregory]\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainDate.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"2037-03-07T14:59[Etc/GMT+1]\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainTime.from(arg),`bad ${arg}`);}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"+401810-08-24\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg));}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"-502572-04-17[u-ca=ISO8601]\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg));}" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"+701256-04-11[u-ca=chinese]\"];for(const arg of invalidStrings){assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(arg));}" = true := by kernel_rfl

end JsProof.Test262.TemporalRejectStrings.Examples

#print axioms JsProof.Objects.Temporal.RejectStrings.short_year
#print axioms JsProof.Objects.Temporal.RejectStrings.consumed
#print axioms JsProof.Objects.Temporal.RejectStrings.over
#print axioms JsProof.Objects.Temporal.RejectStrings.necessary
#print axioms JsProof.Objects.Temporal.RejectStrings.excluded
#print axioms JsProof.Objects.Temporal.RejectStrings.exact_offset
#print axioms JsProof.Objects.Temporal.RejectStrings.monthDay_iso
#print axioms JsProof.Objects.Temporal.RejectStrings.ignored
#print axioms JsProof.Test262.TemporalRejectStrings.throws
#print axioms JsProof.Test262.TemporalRejectStrings.calls
#print axioms JsProof.Test262.TemporalRejectStrings.visit
#print axioms JsProof.Test262.TemporalRejectStrings.verified

#print axioms JsProof.Test262.TemporalRejectStrings.realized
#print axioms JsProof.Test262.TemporalRejectStrings.prove
