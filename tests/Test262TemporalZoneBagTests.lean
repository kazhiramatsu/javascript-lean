import Test262TemporalZoneBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalZoneBag.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const timeZone=\"uTc\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone});assert.sameValue(result.timeZoneId,\"UTC\",\"canonical\");" = true := by kernel_rfl
example : accepts "const timeZone=\"2003-08-09T17:45+03:00[UTC]\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone});assert.sameValue(result.timeZoneId,\"UTC\",\"canonical\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"uTc\";const result1=Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},instance);assert.sameValue(result1,0,\"a\");const result2=Temporal.ZonedDateTime.compare(instance,{year:1970,month:1,day:1,timeZone});assert.sameValue(result2,0,\"b\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"uTc\";assert(instance.equals({year:1970,month:1,day:1,timeZone}),\"ok\");" = true := by kernel_rfl
example : accepts "[\"UTC\",\"-04:00\"].forEach((timeZone)=>{const epoch=new Temporal.ZonedDateTime(0n,timeZone);Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},epoch);Temporal.ZonedDateTime.compare(epoch,{year:1970,month:1,day:1,timeZone});});" = true := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(0n,\"UTC\");assert(instance1.until({year:1970,month:1,day:1,timeZone:\"UTC\"}).blank,\"ok\");const instance2=new Temporal.ZonedDateTime(0n,\"-00:30\");assert(instance2.until({year:1969,month:12,day:31,hour:23,minute:30,timeZone:\"-00:30\"}).blank,\"ok\");" = true := by kernel_rfl
example : accepts "let timeZone=\"2004-07-08T11:42\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone}),\"reject\");timeZone=\"+01:10:00\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone}),\"reject\");" = true := by kernel_rfl
example : accepts "const invalidStrings=[\"-000000-01-02T14:08Z\"];invalidStrings.forEach((timeZone)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone}),\"reject\");});" = true := by kernel_rfl
example : accepts "for(const timeZone of [\"+09:00:02\",\"-05:30:00.2\"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone}),\"reject\");}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"uTc\";instance.since({year:2003,month:1,day:1,timeZone});" = true := by kernel_rfl
example : accepts "const timeZone=\"uTc\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone});assert.sameValue(result.timeZoneId,\"GMT\",\"canonical\");" = false := by kernel_rfl
example : accepts "const timeZone=\"+05:00:00\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone});assert.sameValue(result.timeZoneId,\"UTC\",\"canonical\");" = false := by kernel_rfl
example : accepts "const timeZone=\"uTc\";const result=Temporal.ZonedDateTime.from({year:1000000,month:1,day:1,timeZone});assert.sameValue(result.timeZoneId,\"UTC\",\"canonical\");" = false := by kernel_rfl
example : accepts "const timeZone=\"uTc\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone: 'UTC'});assert.sameValue(result.timeZoneId,\"UTC\",\"canonical\");" = false := by kernel_rfl
example : accepts "const timeZone=\"uTc\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone});assert.sameValue(result.timeZoneId,\"UTC\",\"canonical\");extra();" = false := by kernel_rfl
example : accepts "const timeZone=\"uTc\";const result=Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone});assert.sameValue(other.timeZoneId,\"UTC\",\"canonical\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"uTc\";const result1=Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},instance);assert.sameValue(result1,0,\"a\");const result2=Temporal.ZonedDateTime.compare(instanceXXX,{year:1970,month:1,day:1,timeZone});assert.sameValue(result2,0,\"b\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"uTc\";const result1=Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},instance);assert.sameValue(result1,0,\"a\");const result2=Temporal.ZonedDateTime.compare(instance,{year:1970,month:1,day:1,timeZone});assert.sameValue(result2,1,\"b\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(1n,\"UTC\");const timeZone=\"uTc\";const result1=Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},instance);assert.sameValue(result1,0,\"a\");const result2=Temporal.ZonedDateTime.compare(instance,{year:1970,month:1,day:1,timeZone});assert.sameValue(result2,0,\"b\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"+00:00\";assert(instance.equals({year:1970,month:1,day:1,timeZone}),\"ok\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.ZonedDateTime(0n,\"UTC\");const timeZone=\"uTc\";assert(instance.equals({year:1970,month:1,day:2,timeZone}),\"ok\");" = false := by kernel_rfl
example : accepts "const timeZone=\"uTc\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({year:1970,month:1,day:1,timeZone}),\"reject\");" = false := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(0n,\"UTC\");assert(instance1.until({year:1970,month:1,day:1,timeZone:\"UTC\"}).blank,\"ok\");const instance2=new Temporal.ZonedDateTime(0n,\"-00:30\");assert(instance2.until({year:1969,month:12,day:31,hour:23,minute:29,timeZone:\"-00:30\"}).blank,\"ok\");" = false := by kernel_rfl
example : accepts "const instance1=new Temporal.ZonedDateTime(0n,\"UTC\");assert(instance1.until({year:1970,month:1,day:1,timeZone:\"UTC\"}).blank,\"ok\");const instance2=new Temporal.ZonedDateTime(0n,\"-00:30\");assert(instance1.until({year:1969,month:12,day:31,hour:23,minute:30,timeZone:\"-00:30\"}).blank,\"ok\");" = false := by kernel_rfl
example : accepts "[\"UTC\",\"-04:00\"].forEach((timeZone)=>{const epoch=new Temporal.ZonedDateTime(5n,timeZone);Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},epoch);Temporal.ZonedDateTime.compare(epoch,{year:1970,month:1,day:1,timeZone});});" = false := by kernel_rfl
example : accepts "[\"UTC\",\"-04:00\"].forEach((timeZone)=>{const epoch=new Temporal.ZonedDateTime(0n,timeZone);Temporal.ZonedDateTime.compare({year:1970,month:1,day:1,timeZone},epoch);Temporal.ZonedDateTime.compare(other,{year:1970,month:1,day:1,timeZone});});" = false := by kernel_rfl
example : accepts "let expectedTimeZone=\"UTC\";const instance1=new Temporal.ZonedDateTime(0n,expectedTimeZone);let timeZone=\"2010-01-01T11:26\";assert.throws(RangeError,()=>instance1.until({year:1970,month:1,day:1,timeZone}),\"missing\");[\"+02:00:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>instance1.until({year:1970,month:1,day:1,timeZone}),\"invalid\");});timeZone=\"UTC\";instance1.until({year:1970,month:1,day:1,timeZone});expectedTimeZone=\"+02:00\";const instance2=new Temporal.ZonedDateTime(0n,expectedTimeZone);timeZone=\"+02:00\";instance2.until({year:1970,month:1,day:1,timeZone});expectedTimeZone=\"UTC\";const instance3=new Temporal.ZonedDateTime(0n,expectedTimeZone);timeZone=\"UTC\";instance3.until({year:1970,month:1,day:1,timeZone});timeZone=\"uTc\";instance3.until({year:1970,month:1,day:1,timeZone});timeZone=\"2011-11-11T01:01Z\";instance3.until({year:1970,month:1,day:1,timeZone});" = true := by kernel_rfl
example : accepts "let expectedTimeZone=\"UTC\";const instance1=new Temporal.ZonedDateTime(0n,expectedTimeZone);let timeZone=\"2010-01-01T11:26\";assert.throws(RangeError,()=>instance1.until({year:1970,month:1,day:1,timeZone}),\"missing\");[\"+02:00:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>instance1.until({year:1970,month:1,day:1,timeZone}),\"invalid\");});timeZone=\"UTC\";instance1.until({year:1970,month:1,day:1,timeZone});expectedTimeZone=\"+02:00\";const instance2=new Temporal.ZonedDateTime(0n,expectedTimeZone);timeZone=\"+02:00\";instance2.until({year:1970,month:1,day:1,timeZone});const expectedTimeZone=\"UTC\";const instance3=new Temporal.ZonedDateTime(0n,expectedTimeZone);timeZone=\"UTC\";instance3.until({year:1970,month:1,day:1,timeZone});timeZone=\"uTc\";instance3.until({year:1970,month:1,day:1,timeZone});timeZone=\"2011-11-11T01:01Z\";instance3.until({year:1970,month:1,day:1,timeZone});" = false := by kernel_rfl
example : accepts "let expectedTimeZone=\"UTC\";const instance1=new Temporal.ZonedDateTime(0n,expectedTimeZone);let timeZone=\"2010-01-01T11:26\";assert.throws(RangeError,()=>instance1.until({year:1970,month:1,day:1,timeZone}),\"missing\");[\"+02:00:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>instance1.until({year:1970,month:1,day:1,timeZone}),\"invalid\");});timeZone=\"UTC\";instance1.until({year:1970,month:1,day:1,timeZone});expectedTimeZone=\"+02:00\";const instance2=new Temporal.ZonedDateTime(0n,expectedTimeZone);timeZone=\"+02:00\";instance2.until({year:1970,month:1,day:1,timeZone});expectedTimeZone=\"bogus\";const instance3=new Temporal.ZonedDateTime(0n,expectedTimeZone);timeZone=\"UTC\";instance3.until({year:1970,month:1,day:1,timeZone});timeZone=\"uTc\";instance3.until({year:1970,month:1,day:1,timeZone});timeZone=\"2011-11-11T01:01Z\";instance3.until({year:1970,month:1,day:1,timeZone});" = false := by kernel_rfl

end JsProof.Test262.TemporalZoneBag.Examples

#print axioms JsProof.Test262.TemporalZoneBag.order
#print axioms JsProof.Test262.TemporalZoneBag.numeric
#print axioms JsProof.Test262.TemporalZoneBag.recover
#print axioms JsProof.Test262.TemporalZoneBag.converted
#print axioms JsProof.Test262.TemporalZoneBag.stops

#print axioms JsProof.Test262.TemporalZoneBag.State.later
#print axioms JsProof.Test262.TemporalZoneBag.live
#print axioms JsProof.Test262.TemporalZoneBag.getter
#print axioms JsProof.Test262.TemporalZoneBag.Peer.later
#print axioms JsProof.Test262.TemporalZoneBag.allocate
#print axioms JsProof.Test262.TemporalZoneBag.prepare
#print axioms JsProof.Test262.TemporalZoneBag.copy
#print axioms JsProof.Test262.TemporalZoneBag.readBlank
#print axioms JsProof.Test262.TemporalZoneBag.measure
#print axioms JsProof.Test262.TemporalZoneBag.range
#print axioms JsProof.Test262.TemporalZoneBag.present
#print axioms JsProof.Test262.TemporalZoneBag.returned
#print axioms JsProof.Test262.TemporalZoneBag.finish
#print axioms JsProof.Test262.TemporalZoneBag.ready
#print axioms JsProof.Test262.TemporalZoneBag.call
#print axioms JsProof.Test262.TemporalZoneBag.step
#print axioms JsProof.Test262.TemporalZoneBag.execute
#print axioms JsProof.Test262.TemporalZoneBag.run
#print axioms JsProof.Test262.TemporalZoneBag.verified
#print axioms JsProof.Test262.TemporalZoneBag.realized



#print axioms JsProof.Test262.TemporalZoneBag.prove
