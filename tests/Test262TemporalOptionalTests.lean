import Test262TemporalOptional
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalOptional.Examples
open Objects.Temporal

def passes (helpers : Bool) (s : String) := ((lexAll s).toOption.bind parse).any (check helpers)

example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));" = true := by kernel_rfl
example : passes false "const oneProperty={hours:3};const allProperties={hours:3,years:0,seconds:0};const resultWithout=Temporal.Duration.compare(oneProperty,oneProperty);const resultWith=Temporal.Duration.compare(allProperties,allProperties);assert.sameValue(resultWithout,resultWith);" = true := by kernel_rfl
example : passes true "const oneProperty={hours:3};const allProperties={hours:3,years:0,seconds:0};const resultWithout=Temporal.Duration.from(oneProperty);const resultWith=Temporal.Duration.from(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = true := by kernel_rfl
example : passes false "const instance=new Temporal.Instant(345n);const oneProperty={hours:3};const allProperties={hours:3,years:0,seconds:0};const resultWithout=instance.add(oneProperty);const resultWith=instance.add(allProperties);assert(resultWithout.equals(resultWith));" = true := by kernel_rfl
example : passes true "const instance=new Temporal.PlainTime(2);const oneProperty={hour:7};const allProperties={hour:7,minute:0};const resultWithout=instance.until(oneProperty);const resultWith=instance.until(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = true := by kernel_rfl
example : passes true "const timeZone='UTC';const instance=new Temporal.ZonedDateTime(0n,timeZone);const oneProperty={year:2032,month:2,day:29,timeZone};const allProperties={year:2032,month:2,day:29,timeZone,offset:'+00:00'};const resultWithout=instance.until(oneProperty);const resultWith=instance.until(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = true := by kernel_rfl
example : passes false "const instance=new Temporal.PlainDate(2032,3,1);const oneProperty={hour:9};const allProperties={minute:0,hour:9,};const resultWithout=instance.toZonedDateTime({plainTime:oneProperty,timeZone:'UTC'});const resultWith=instance.toZonedDateTime({plainTime:allProperties,timeZone:'UTC'});assert(resultWithout.equals(resultWith));" = true := by kernel_rfl
example : passes false "const instance=new Temporal.PlainYearMonth(2002,2);const oneProperty={months:1};const allProperties={months:1,years:0};const resultWithout=instance.subtract(oneProperty);const resultWith=instance.subtract(allProperties);assert(resultWithout.equals(resultWith));" = true := by kernel_rfl
example : passes true "const instance=new Temporal.Duration(0,0,0,0,1);const oneProperty={hours:3};const allProperties={hours:3,years:0,seconds:0};const resultWithout=instance.add(oneProperty);const resultWith=instance.add(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = true := by kernel_rfl
example : passes false "const instance=new Temporal.ZonedDateTime(1_234_000n,'UTC');const oneProperty={second:2};const allProperties={second:2,millisecond:0};const resultWithout=instance.withPlainTime(oneProperty);const resultWith=instance.withPlainTime(allProperties);assert(resultWithout.equals(resultWith));" = true := by kernel_rfl
example : passes false "const oneProperty={minute:0};const allProperties={minute:0,second:0};const resultWithout=Temporal.PlainTime.from(oneProperty);const resultWith=Temporal.PlainTime.from(allProperties);assert(resultWithout.equals(resultWith));" = true := by kernel_rfl
example : passes false "const instance=new Temporal.PlainDateTime(2021,7,1);const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=instance.equals(oneProperty);const resultWith=instance.equals(allProperties);assert.sameValue(resultWithout,resultWith);" = true := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',nanosecond:1};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'nope',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(oneProperty);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={day:1,year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert.sameValue(resultWithout,resultWith);" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWithout));" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:0,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));false;" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,minute:Infinity,calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const oneProperty={year:2032,month:2,day:29};const allProperties={year:2032,month:2,day:29,monthCode:'M01',calendar:'iso8601',};const resultWithout=Temporal.PlainDateTime.from(oneProperty);const resultWith=Temporal.PlainDateTime.from(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const instance=new Temporal.PlainTime(2);const oneProperty={hour:7};const allProperties={hour:7,minute:0};const resultWithout=instance.until(oneProperty);const resultWith=instance.until(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = false := by kernel_rfl
example : passes true "const instance=new Temporal.PlainTime(2);const oneProperty={hour:7};const allProperties={hour:7,minute:0};const resultWithout=instance.until(oneProperty);const resultWith=instance.since(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = false := by kernel_rfl
example : passes true "const instance=new Temporal.ZonedDateTime(0n,timeZone);const oneProperty={year:2032,month:2,day:29,timeZone};const allProperties={year:2032,month:2,day:29,timeZone,offset:'+00:00'};const resultWithout=instance.until(oneProperty);const resultWith=instance.until(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = false := by kernel_rfl
example : passes true "const timeZone='UTC';const instance=new Temporal.ZonedDateTime(0n,timeZone);const oneProperty={year:2032,month:2,day:29,timeZone};const allProperties={year:2032,month:2,day:29,timeZone,offset:'+02:00'};const resultWithout=instance.until(oneProperty);const resultWith=instance.until(allProperties);TemporalHelpers.assertDurationsEqual(resultWithout,resultWith);" = false := by kernel_rfl
example : passes false "const oneProperty={hours:3};const allProperties={hours:3,years:0,seconds:0};const resultWithout=Temporal.Duration.compare(oneProperty,oneProperty);const resultWith=Temporal.Duration.compare(allProperties,oneProperty);assert.sameValue(resultWithout,resultWith);" = false := by kernel_rfl
example : passes false "const instance=new Temporal.Instant(1n);const oneProperty={days:1};const allProperties={days:1};const resultWithout=instance.add(oneProperty);const resultWith=instance.add(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl
example : passes false "const oneProperty={};const allProperties={};const resultWithout=Temporal.PlainTime.from(oneProperty);const resultWith=Temporal.PlainTime.from(allProperties);assert(resultWithout.equals(resultWith));" = false := by kernel_rfl

end JsProof.Test262.TemporalOptional.Examples

#print axioms JsProof.Test262.TemporalOptional.civil_fields
#print axioms JsProof.Test262.TemporalOptional.converted
#print axioms JsProof.Test262.TemporalOptional.Converted.valid
#print axioms JsProof.Test262.TemporalOptional.computed
#print axioms JsProof.Test262.TemporalOptional.argument
#print axioms JsProof.Test262.TemporalOptional.Argument.direct
#print axioms JsProof.Test262.TemporalOptional.receive
#print axioms JsProof.Test262.TemporalOptional.call
#print axioms JsProof.Test262.TemporalOptional.Equality.preserved
#print axioms JsProof.Test262.TemporalOptional.Equality.get
#print axioms JsProof.Test262.TemporalOptional.Example.live
#print axioms JsProof.Test262.TemporalOptional.Example.clean
#print axioms JsProof.Test262.TemporalOptional.Example.equality
#print axioms JsProof.Test262.TemporalOptional.pair
#print axioms JsProof.Test262.TemporalOptional.observed
#print axioms JsProof.Test262.TemporalOptional.some_hit
#print axioms JsProof.Test262.TemporalOptional.checked
#print axioms JsProof.Test262.TemporalOptional.execute
#print axioms JsProof.Test262.TemporalOptional.verified
#print axioms JsProof.Test262.TemporalOptional.realized

#print axioms JsProof.Test262.TemporalOptional.prove
