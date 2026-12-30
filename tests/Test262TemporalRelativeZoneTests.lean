import Test262TemporalRelativeZone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRelativeZone.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "[\"2020-06-01T00:00-06:30:00.00\",\"2020-06-01T12:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);});" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);[\"UTC\",\"-03:15\",\"2020-12-31T23:59:60+01[UTC]\"].forEach((timeZone)=>{instance.total({unit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});});" = true := by kernel_rfl
example : accepts "const invalidStrings=[\"-000000-06-01T00:00Z\"];const instance=new Temporal.Duration(1);invalidStrings.forEach((timeZone)=>{assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),\"label\");});" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);let timeZone=\"2024-11-07T09:21+02[UTC]\";instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});timeZone=\"2022-02-01T17:38[+02:30:60]\";assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);" = true := by kernel_rfl
example : accepts "let timeZone=\"2024-11-08T12:05Z\";Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}});" = true := by kernel_rfl
example : accepts "[\"2020-06-01T00:00-06:30\",\"2020-06-01T12:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);});" = false := by kernel_rfl
example : accepts "[\"2020-06-01T00:00-06:30:00.00\",\"2020-06-01T12:00\"].forEach((timeZone)=>{assert.throws(TypeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);});" = false := by kernel_rfl
example : accepts "[\"2020-06-01T00:00-06:30:00.00\",\"2020-06-01T12:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${z} with a sub-minute offset is not a valid time zone`);});" = false := by kernel_rfl
example : accepts "[\"2020-06-01T00:00-06:30:00.00\",\"2020-06-01T12:00\"].forEach((timeZone)=>{assert.throws(RangeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(1),{relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);[\"UTC\",\"-03:15\",\"2020-12-31T23:59:60+01[UTC]\"].forEach((timeZone)=>{instance.total({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);[\"No/Such\",\"-03:15\",\"2020-12-31T23:59:60+01[UTC]\"].forEach((timeZone)=>{instance.total({unit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);[\"UTC\",\"-03:15\",\"2020-12-31T23:59:60+01[UTC]\"].forEach((timeZone)=>{instance.total({unit:\"months\",relativeTo:{year:2000,month:5,day:1,timeZone}});});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);[\"UTC\",\"-03:15\",\"2020-12-31T23:59:60+01[UTC]\"].forEach((timeZone)=>{instance.total({unit:\"years\",relativeTo:{year:2000,month:5,day:2,timeZone}});});" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"+000000-06-01T00:00Z\"];const instance=new Temporal.Duration(1);invalidStrings.forEach((timeZone)=>{assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),\"label\");});" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"-000000-06-01T00:00Z\"];const instance=new Temporal.Duration(1);invalidStrings.forEach((other)=>{assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),\"label\");});" = false := by kernel_rfl
example : accepts "const invalidStrings=[\"-000000-06-01T00:00Z\"];const instance=new Temporal.Duration(1);others.forEach((timeZone)=>{assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),\"label\");});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);let timeZone=\"2024-11-07T09:21+02[UTC]\";instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});timeZone=\"2022-02-01T17:38[+02:30]\";assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);let timeZone=\"2024-11-07T09:21+02[UTC]\";instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});let timeZone=\"2022-02-01T17:38[+02:30:60]\";assert.throws(RangeError,()=>instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}}),`ISO string ${timeZone} with a sub-minute offset is not a valid time zone`);" = false := by kernel_rfl
example : accepts "timeZone=\"2024-11-08T12:05Z\";Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}});" = false := by kernel_rfl
example : accepts "let timeZone=\"2024-11-08T12:05Z\";Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(),{relativeTo:{year:2000,month:5,day:2,timeZone}});f();" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(1);[].forEach((timeZone)=>{instance.round({largestUnit:\"months\",relativeTo:{year:2000,month:5,day:2,timeZone}});});" = false := by kernel_rfl

end JsProof.Test262.TemporalRelativeZone.Examples

#print axioms JsProof.Test262.TemporalRelativeZone.admitted
#print axioms JsProof.Test262.TemporalRelativeZone.verdict
#print axioms JsProof.Test262.TemporalRelativeZone.difference
#print axioms JsProof.Test262.TemporalRelativeZone.complete
#print axioms JsProof.Test262.TemporalRelativeZone.reads
#print axioms JsProof.Test262.TemporalRelativeZone.outcome
#print axioms JsProof.Test262.TemporalRelativeZone.construct
#print axioms JsProof.Test262.TemporalRelativeZone.Ready.keep
#print axioms JsProof.Test262.TemporalRelativeZone.initial
#print axioms JsProof.Test262.TemporalRelativeZone.arguments
#print axioms JsProof.Test262.TemporalRelativeZone.call
#print axioms JsProof.Test262.TemporalRelativeZone.runBlock
#print axioms JsProof.Test262.TemporalRelativeZone.verified

#print axioms JsProof.Test262.TemporalRelativeZone.prove
