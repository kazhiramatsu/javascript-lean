import Test262TemporalOffsetMismatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalOffsetMismatch.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"reject\"}));" = true := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const datetime=new Temporal.ZonedDateTime(0n,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(properties,datetime));assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(datetime,properties));" = true := by kernel_rfl
example : accepts "const obj={year:2008,month:2,day:29,hour:3,offset:\"+00:59\",timeZone:\"UTC\"};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(obj), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(obj,{offset:\"reject\"}));assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"1999-12-31T23:58+01:23[UTC]\"), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"1999-12-31T23:58+01:23[UTC]\",{offset:\"reject\"}));" = true := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>instance.since(properties));" = true := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>instance.until(properties));" = true := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>instance.equals(properties));" = true := by kernel_rfl
example : accepts "const duration1=new Temporal.Duration(0,0,1);const duration2=new Temporal.Duration(1,0);assert.throws(RangeError,()=>Temporal.Duration.compare(duration1,duration2,{relativeTo:\"2019-08-21T00:00-00:00[-02:00]\"}));assert.throws(RangeError,()=>Temporal.Duration.compare(duration1,duration2,{relativeTo:\"1999-12-31T23:58+01:23[UTC]\"}));" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1,2);const relativeTo=\"1999-12-31T23:58+01:23[UTC]\";assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo}), \"failure\");const instance2=new Temporal.Duration(0,0,2,3);assert.throws(RangeError,()=>instance2.round({smallestUnit:\"seconds\",relativeTo:\"2019-08-21T00:00-00:00[-02:00]\"}));" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1,2);const relativeTo=\"1999-12-31T23:58+01:23[UTC]\";assert.throws(RangeError,()=>instance.total({unit:\"months\",relativeTo}), \"failure\");const instance2=new Temporal.Duration(0,0,2,3);assert.throws(RangeError,()=>instance2.total({unit:\"seconds\",relativeTo:\"2019-08-21T00:00-00:00[-02:00]\"}));" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"2019-08-21T00:00-00:00[-02:00:00]\"}));" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.round({smallestUnit:\"months\",relativeTo:\"1999-12-31T23:58+01:23[+00:00:38]\"}));" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"2019-08-21T00:00-02:00:00.000000001[-02:00]\"}));" = true := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"-01:23\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"reject\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"prefer\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"use\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"ignore\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2010,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"reject\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"+00:60\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"reject\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const datetime=new Temporal.ZonedDateTime(0n,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(properties,datetime));assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(properties,datetime));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const datetime=new Temporal.ZonedDateTime(0,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(properties,datetime));assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(datetime,properties));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const datetime=new Temporal.ZonedDateTime(1n,timeZone);const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(properties,datetime));assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(datetime,properties));" = false := by kernel_rfl
example : accepts "const obj={year:2008,month:2,day:29,hour:3,offset:\"+00:59\",timeZone:\"Mars\"};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(obj), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(obj,{offset:\"reject\"}));assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"1999-12-31T23:58+01:23[UTC]\"), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"1999-12-31T23:58+01:23[UTC]\",{offset:\"reject\"}));" = false := by kernel_rfl
example : accepts "const obj={year:2008,month:2,day:29,hour:3,offset:\"+00:59\",timeZone:\"UTC\"};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(obj), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(obj,{offset:\"reject\"}));assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"2019-08-21T00:00-00:00[-02:00]\"), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"1999-12-31T23:58+01:23[UTC]\",{offset:\"reject\"}));" = false := by kernel_rfl
example : accepts "const duration1=new Temporal.Duration(0,0,1);const duration2=new Temporal.Duration(1,0);assert.throws(RangeError,()=>Temporal.Duration.compare(duration2,duration1,{relativeTo:\"2019-08-21T00:00-00:00[-02:00]\"}));assert.throws(RangeError,()=>Temporal.Duration.compare(duration1,duration2,{relativeTo:\"1999-12-31T23:58+01:23[UTC]\"}));" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1,2);const relativeTo=\"1999-12-31T23:58+01:23[UTC]\";assert.throws(RangeError,()=>instance.round({largestUnit:\"junk\",relativeTo}), \"failure\");const instance2=new Temporal.Duration(0,0,2,3);assert.throws(RangeError,()=>instance2.round({smallestUnit:\"seconds\",relativeTo:\"2019-08-21T00:00-00:00[-02:00]\"}));" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1,2);const relativeTo=\"1999-12-31T23:58+01:23[UTC]\";assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo}), \"failure\");const instance2=new Temporal.Duration(0,0,2,3);assert.throws(RangeError,()=>instance.round({smallestUnit:\"seconds\",relativeTo:\"2019-08-21T00:00-00:00[-02:00]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"2019-08-21T00:00-02:00[-02:00]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"2019-08-21T00:00-02:00:00.000000000[-02:00]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"1999-12-31T23:58-00:00[UTC]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"1999-12-31T23:58+01:23[]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"1999-12-31T23:58+01:23[+01:23]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"1999-12-31T23:58+01:23[Mars]\"}));" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(0,1,1);assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo:\"1999-12-31T23:58Z[UTC]\"}));" = false := by kernel_rfl
example : accepts "const timeZone=\"-01:23\";const properties={year:2008,month:2,day:29,offset:\"+00:59\",timeZone};assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties), \"failure\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(properties,{offset:\"reject\"}));f();" = false := by kernel_rfl

end JsProof.Test262.TemporalOffsetMismatch.Examples

#print axioms JsProof.Objects.Temporal.OffsetMismatch.unique
#print axioms JsProof.Objects.Temporal.OffsetMismatch.rounded
#print axioms JsProof.Objects.Temporal.OffsetMismatch.accepts_iff
#print axioms JsProof.Objects.Temporal.OffsetMismatch.rejected
#print axioms JsProof.Test262.TemporalOffsetMismatch.invalid_rejects
#print axioms JsProof.Test262.TemporalOffsetMismatch.examined
#print axioms JsProof.Test262.TemporalOffsetMismatch.explicit
#print axioms JsProof.Test262.TemporalOffsetMismatch.Peer.more
#print axioms JsProof.Test262.TemporalOffsetMismatch.Peer.ready
#print axioms JsProof.Test262.TemporalOffsetMismatch.copy
#print axioms JsProof.Test262.TemporalOffsetMismatch.started
#print axioms JsProof.Test262.TemporalOffsetMismatch.resolve
#print axioms JsProof.Test262.TemporalOffsetMismatch.attempt
#print axioms JsProof.Test262.TemporalOffsetMismatch.bagCalls
#print axioms JsProof.Test262.TemporalOffsetMismatch.stringCalls
#print axioms JsProof.Test262.TemporalOffsetMismatch.initial
#print axioms JsProof.Test262.TemporalOffsetMismatch.zoned
#print axioms JsProof.Test262.TemporalOffsetMismatch.access
#print axioms JsProof.Test262.TemporalOffsetMismatch.durationCall
#print axioms JsProof.Test262.TemporalOffsetMismatch.one
#print axioms JsProof.Test262.TemporalOffsetMismatch.verified


#print axioms JsProof.Test262.TemporalOffsetMismatch.prove
