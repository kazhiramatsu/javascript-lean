import Test262TemporalTimeDesignator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalTimeDesignator.Examples
open Objects.Temporal

def accepts (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : accepts false "const arg=\"2013-01-02\";const instance=new Temporal.PlainTime(0,2);assert.throws(RangeError,()=>instance.until(arg),\"date\");" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainTime(0,2);const validStrings=[\"t00:02\",\"T0002\"];validStrings.forEach((arg)=>{const result=instance.equals(arg);assert.sameValue(result,true,\"yes\");});" = true := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(1,2);const validStrings=[\"t00:02\",\"T0002\"];validStrings.forEach((arg)=>{const result=instance.since(arg);TemporalHelpers.assertDuration(result,0,0,0,0,1,0,0,0,0,0,\"yes\");});" = true := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(0,2);TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((string)=>{let arg=string;assert.throws(RangeError,()=>instance.until(arg),\"date\");arg=`T${string}`;instance.until(arg);arg=` ${string}`;assert.throws(RangeError,()=>instance.until(arg),\"date\");});TemporalHelpers.ISO.plainTimeStringsUnambiguous().forEach((arg)=>instance.until(arg));" = true := by kernel_rfl
example : accepts false "const arg=\"00:03\";const instance=new Temporal.PlainTime(0,2);assert.throws(RangeError,()=>instance.until(arg),\"date\");" = false := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainTime(0,2);const validStrings=[\"t00:02\",\"0002\"];validStrings.forEach((arg)=>{const result=instance.equals(arg);assert.sameValue(result,true,\"yes\");});" = true := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainTime(0,2);const validStrings=[\"t00:02\",\"T0003\"];validStrings.forEach((arg)=>{const result=instance.equals(arg);assert.sameValue(result,true,\"yes\");});" = false := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainTime(1,2);const validStrings=[\"t00:02\",\"T0002\"];validStrings.forEach((arg)=>{const result=instance.since(arg);TemporalHelpers.assertDuration(result,0,0,0,0,1,0,0,0,0,0,\"yes\");});" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(1,2);const validStrings=[\"t00:02\",\"T0002\"];validStrings.forEach((arg)=>{const result=instance.until(arg);TemporalHelpers.assertDuration(result,0,0,0,0,1,0,0,0,0,0,\"yes\");});" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(0,2);TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((string)=>{let arg=string;assert.throws(RangeError,()=>instance.until(arg),\"date\");arg=`T${string}`;instance.until(arg);arg=`T${string}`;assert.throws(RangeError,()=>instance.until(arg),\"date\");});TemporalHelpers.ISO.plainTimeStringsUnambiguous().forEach((arg)=>instance.until(arg));" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(0,2);TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((string)=>{const arg=string;assert.throws(RangeError,()=>instance.until(arg),\"date\");arg=`T${string}`;instance.until(arg);arg=` ${string}`;assert.throws(RangeError,()=>instance.until(arg),\"date\");});TemporalHelpers.ISO.plainTimeStringsUnambiguous().forEach((arg)=>instance.until(arg));" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(0,2);TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((string)=>{let arg=string;assert.throws(RangeError,()=>instance.until(arg),\"date\");arg=`T${arg}`;instance.until(arg);arg=` ${string}`;assert.throws(RangeError,()=>instance.until(arg),\"date\");});TemporalHelpers.ISO.plainTimeStringsUnambiguous().forEach((arg)=>instance.until(arg));" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(0,2);TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((string)=>{let arg=string;assert.throws(RangeError,()=>instance.until(arg),\"date\");arg=`T${string}`;instance.until(arg);arg=` ${string}`;assert.throws(RangeError,()=>instance.until(arg),\"date\");});TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((arg)=>instance.until(arg));" = false := by kernel_rfl
example : accepts true "const instance=new Temporal.PlainTime(0,2);TemporalHelpers.ISO.plainTimeStringsAmbiguous().forEach((string)=>{let arg=string;assert.throws(RangeError,()=>instance.until(arg),\"date\");arg=`T${string}`;instance.until(arg);arg=` ${string}`;assert.throws(RangeError,()=>instance.until(arg),\"date\");});TemporalHelpers.ISO.plainTimeStringsUnambiguous().forEach((arg)=>instance.until(arg));extra();" = false := by kernel_rfl
example : accepts false "const instance=new Temporal.PlainTime(1,2);const validStrings=[\"t01:02\",\"0102\"];validStrings.forEach((arg)=>{const result=instance.equals(arg);assert.sameValue(result,true,\"yes\");});" = false := by kernel_rfl

end JsProof.Test262.TemporalTimeDesignator.Examples

#print axioms JsProof.Objects.Temporal.TimeDesignator.leap
#print axioms JsProof.Objects.Temporal.TimeDesignator.shortMonth
#print axioms JsProof.Objects.Temporal.TimeDesignator.optionalDash
#print axioms JsProof.Objects.Temporal.TimeDesignator.wrongMonth
#print axioms JsProof.Objects.Temporal.TimeDesignator.requireAll
#print axioms JsProof.Objects.Temporal.TimeDesignator.inspect
#print axioms JsProof.Objects.Temporal.TimeDesignator.filtered
#print axioms JsProof.Objects.Temporal.TimeDesignator.read_valid
#print axioms JsProof.Objects.Temporal.TimeDesignator.clock
#print axioms JsProof.Objects.Temporal.TimeDesignator.denied
#print axioms JsProof.Objects.Temporal.TimeDesignator.unique
#print axioms JsProof.Objects.Temporal.TimeDesignator.classified
#print axioms JsProof.Objects.Temporal.TimeDesignator.valid
#print axioms JsProof.Objects.Temporal.TimeDesignator.date_only
#print axioms JsProof.Objects.Temporal.TimeDesignator.no_time
#print axioms JsProof.Objects.Temporal.TimeDesignator.no_overlap

#print axioms JsProof.Test262.TemporalTimeDesignator.answer
#print axioms JsProof.Test262.TemporalTimeDesignator.observed_fields
#print axioms JsProof.Test262.TemporalTimeDesignator.supported
#print axioms JsProof.Test262.TemporalTimeDesignator.call
#print axioms JsProof.Test262.TemporalTimeDesignator.bindings
#print axioms JsProof.Test262.TemporalTimeDesignator.trials
#print axioms JsProof.Test262.TemporalTimeDesignator.mixed
#print axioms JsProof.Test262.TemporalTimeDesignator.run
#print axioms JsProof.Test262.TemporalTimeDesignator.verified
#print axioms JsProof.Test262.TemporalTimeDesignator.realized


#print axioms JsProof.Test262.TemporalTimeDesignator.prove
