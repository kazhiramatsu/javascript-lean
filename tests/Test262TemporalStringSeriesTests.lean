import Test262TemporalStringSeries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalStringSeries.Examples
open Objects.Temporal StringSeries

def accepts (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : accepts false "const str=\"1970-01-01T02:00[-00:40]\";const result=Temporal.ZonedDateTime.from(str);assert.sameValue(result.epochNanoseconds,9600_000_000_000n,\"compare\");assert.sameValue(result.timeZoneId,\"-00:40\",\"compare\");" = true := by kernel_rfl
example : accepts false "const str=\"1970-01-01T02:00[-00:40]\";const result=Temporal.ZonedDateTime.from(str);assert.sameValue(result.epochNanoseconds,8600_000_000_000n,\"compare\");assert.sameValue(result.timeZoneId,\"-00:40\",\"compare\");" = false := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06\";assert.sameValue(Temporal.Instant.compare(str,epoch),0,\"compare\");assert.sameValue(Temporal.Instant.compare(epoch,str),0,\"compare\");" = true := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06[UTC][u-ca=hebrew]\";assert.sameValue(Temporal.Instant.compare(str,epoch),0,\"compare\");" = true := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06[Etc/Ignored]\";assert.sameValue(Temporal.Instant.compare(epoch,str),0,\"compare\");" = true := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06[UTC]\";assert.sameValue(Temporal.Instant.compare(str,epoch),-0,\"compare\");" = false := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T02:00\";assert.throws(RangeError,()=>Temporal.Instant.compare(str,epoch),\"fault\");assert.throws(RangeError,()=>Temporal.Instant.compare(epoch,str),\"fault\");" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.Instant(0n);const str=\"1970-01-01T02:00Z\";const result=instance.equals(str);assert.sameValue(result,false,\"compare\");" = true := by kernel_rfl
example : accepts true "const instance=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06\";const result2=instance.since(str);TemporalHelpers.assertDuration(result2,0,0,0,0,0,0,0,0,0,0,\"zero\");" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06\";const result2=instance.since(str);TemporalHelpers.assertDuration(result2,0,0,0,0,0,0,0,0,0,0,\"zero\");" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.Instant(0n);const str=\"1970-01-01T00:01:06+00:01:06\";const result2=instance.since(str);TemporalHelpers.assertDuration(result2,0,0,0,0,0,0,0,0,1,0,\"zero\");" = false := by kernel_rfl
example : accepts false "for(const str of [\"2000-01-01T00:00+02:01:03[+02:01:03]\",\"2000-01-01T00:00+02:01:03[+02:01:00]\",]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str),`bad ${str}`);}" = true := by kernel_rfl
example : accepts false "for(const str of [\"2000-01-01T00:00+02:01:03[+02:01:03]\",\"2000-01-01T00:00+02:01:03[+02:01:00]\",]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str),`bad ${str++}`);}" = false := by kernel_rfl
example : accepts false "[\"2000-01-01T00:00+02:01:03[+02:01:03]\"].forEach((str)=>{assert.throws(RangeError,()=>Temporal.Instant.from(str),\"fault\");});" = true := by kernel_rfl
example : accepts false "[\"2000-01-01T00:00+02:01:03[+02:01:03]\"].forEach((str)\n=>{assert.throws(RangeError,()=>Temporal.Instant.from(str),\"fault\");});" = false := by kernel_rfl
example : accepts false "const str=\"1970-01-01T02:00+01:00[-00:40]\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str),\"fault\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str,{offset:\"reject\"}),\"fault\");const result=Temporal.ZonedDateTime.from(str,{offset:\"ignore\"});assert.sameValue(result.epochNanoseconds,9600_000_000_000n,\"compare\");assert.sameValue(result.timeZoneId,\"-00:40\",\"compare\");" = true := by kernel_rfl
example : accepts false "const str=\"1970-01-01T02:00+01:00[-00:40]\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str,{offset:\"ignore\"}),\"fault\");" = false := by kernel_rfl
example : accepts false "let str=\"1970-01-01T02:00\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str),\"fault\");str=\"1970-01-01T02:00[-00:40]\";const result=Temporal.ZonedDateTime.from(str);assert.sameValue(result.epochNanoseconds,9600_000_000_000n,\"compare\");" = true := by kernel_rfl
example : accepts false "let str=\"1970-01-01T02:00\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str),\"fault\");str=\"1970-01-01T02:00[-00:40]\";const result=Temporal.ZonedDateTime.from(str);assert.sameValue(result.epochNanoseconds,9600_000_000_000n,\"compare\");const result=Temporal.ZonedDateTime.from(str);assert.sameValue(result.epochNanoseconds,9600_000_000_000n,\"compare\");" = false := by kernel_rfl
example : accepts false "const str=\"not parsed\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(str),\"fault\");" = false := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T02:00\";assert.throws(RangeError,()=>Temporal.Instant.compare(str,instance),\"fault\");" = false := by kernel_rfl
example : accepts false "const epoch=new Temporal.Instant(0n);const str=\"1970-01-01T02:00\";assert.throws(TypeError,()=>Temporal.Instant.compare(str,epoch),\"fault\");" = false := by kernel_rfl
example : accepts false "const str=\"1970-01-01T02:00[-00:40]\";const result=Temporal.ZonedDateTime.from(str);assert.sameValue(result.epochNanoseconds,9600_000_000_000n,\"compare\");assert.sameValue(result.timeZoneId,\"-00:40\",\"compare\");str=\"x\";" = false := by kernel_rfl
example : accepts false "const str=\"1970-01-01T02:00\";assert.throws(RangeError,()\n=>Temporal.ZonedDateTime.from(str),\"fault\");" = false := by kernel_rfl

end JsProof.Test262.TemporalStringSeries.Examples

#print axioms JsProof.Objects.Temporal.StringSeries.Point.valid
#print axioms JsProof.Objects.Temporal.StringSeries.difference_value
#print axioms JsProof.Objects.Temporal.StringSeries.equal_iff
#print axioms JsProof.Objects.Temporal.StringSeries.zero_iff
#print axioms JsProof.Objects.Temporal.StringSeries.subminute_invalid
#print axioms JsProof.Objects.Temporal.StringSeries.parsed_iff
#print axioms JsProof.Objects.Temporal.StringSeries.unique
#print axioms JsProof.Objects.Temporal.StringSeries.instant_ignores_annotations
#print axioms JsProof.Test262.TemporalStringSeries.listed
#print axioms JsProof.Test262.TemporalStringSeries.converted
#print axioms JsProof.Test262.TemporalStringSeries.trial
#print axioms JsProof.Test262.TemporalStringSeries.Home.more
#print axioms JsProof.Test262.TemporalStringSeries.Initial.live
#print axioms JsProof.Test262.TemporalStringSeries.Ext.plain
#print axioms JsProof.Test262.TemporalStringSeries.Ext.refl
#print axioms JsProof.Test262.TemporalStringSeries.Ext.next
#print axioms JsProof.Test262.TemporalStringSeries.brand
#print axioms JsProof.Test262.TemporalStringSeries.Stored.ready
#print axioms JsProof.Test262.TemporalStringSeries.Stored.more
#print axioms JsProof.Test262.TemporalStringSeries.allocate
#print axioms JsProof.Test262.TemporalStringSeries.copy
#print axioms JsProof.Test262.TemporalStringSeries.Present.more
#print axioms JsProof.Test262.TemporalStringSeries.Present.extend
#print axioms JsProof.Test262.TemporalStringSeries.setup
#print axioms JsProof.Test262.TemporalStringSeries.needs_peer
#print axioms JsProof.Test262.TemporalStringSeries.receiver
#print axioms JsProof.Test262.TemporalStringSeries.peer
#print axioms JsProof.Test262.TemporalStringSeries.explicit
#print axioms JsProof.Test262.TemporalStringSeries.start
#print axioms JsProof.Test262.TemporalStringSeries.epoch
#print axioms JsProof.Test262.TemporalStringSeries.access
#print axioms JsProof.Test262.TemporalStringSeries.binding
#print axioms JsProof.Test262.TemporalStringSeries.readings
#print axioms JsProof.Test262.TemporalStringSeries.duration
#print axioms JsProof.Test262.TemporalStringSeries.answer
#print axioms JsProof.Test262.TemporalStringSeries.finish
#print axioms JsProof.Test262.TemporalStringSeries.invoke
#print axioms JsProof.Test262.TemporalStringSeries.probes
#print axioms JsProof.Test262.TemporalStringSeries.updates
#print axioms JsProof.Test262.TemporalStringSeries.mutable_string
#print axioms JsProof.Test262.TemporalStringSeries.sources
#print axioms JsProof.Test262.TemporalStringSeries.rows
#print axioms JsProof.Test262.TemporalStringSeries.parameter
#print axioms JsProof.Test262.TemporalStringSeries.visit
#print axioms JsProof.Test262.TemporalStringSeries.repeated
#print axioms JsProof.Test262.TemporalStringSeries.swept
#print axioms JsProof.Test262.TemporalStringSeries.verified
#print axioms JsProof.Test262.TemporalStringSeries.realized



#print axioms JsProof.Test262.TemporalStringSeries.prove
