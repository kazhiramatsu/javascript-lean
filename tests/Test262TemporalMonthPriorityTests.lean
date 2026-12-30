import Test262TemporalMonthPriority
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthPriority.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({year:Symbol(),monthCode:'M1X',day:5}),'bad field');assert.throws(TypeError,()=>Temporal.PlainDate.from({year:Symbol(),monthCode:'M00L',day:5}),'bad field');" = true := by kernel_rfl
example : accepts "[\"M00\",\"M17L\",\"M03L\"].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);var monthNumber=Number(monthCode.slice(1,3))+(monthCode.length-3);assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:monthNumber,monthCode,day:8}),`fault ${monthCode}`);var clampedMonthNumber=monthNumber<1?1:monthNumber>12?12:monthNumber;assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:clampedMonthNumber,monthCode,day:8}),`fault ${monthCode}`);});" = true := by kernel_rfl
example : accepts "['x7','M07L'].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({monthCode,year:2027}),`fault ${monthCode}`);});" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDateTime.from({year:2003,month:2,monthCode:'M12',day:6}),'bad field');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({year:Symbol(),monthCode:'M00',day:5}),'bad field');" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainMonthDay.from({year:Symbol(),monthCode:'M12',day:5}),'bad field');" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.ZonedDateTime.from({timeZone:'UTC',year:Symbol(),monthCode:'M18'}),'bad field');" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainDate.from({year:Symbol(),monthCode:'M1X',day:5}),'bad field');" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({year:Symbol(),monthCode:'M00L',day:5}),'bad field');" = false := by kernel_rfl
example : accepts "[\"M00\",\"M17L\",\"M03L\"].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);var monthNumber=Number(monthCode.slice(2,3))+(monthCode.length-3);assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:monthNumber,monthCode,day:8}),`fault ${monthCode}`);var clampedMonthNumber=monthNumber<1?1:monthNumber>12?12:monthNumber;assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:clampedMonthNumber,monthCode,day:8}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "[\"M00\",\"M10\",\"M03L\"].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);var monthNumber=Number(monthCode.slice(1,3))+(monthCode.length-3);assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:monthNumber,monthCode,day:8}),`fault ${monthCode}`);var clampedMonthNumber=monthNumber<1?1:monthNumber>12?12:monthNumber;assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:clampedMonthNumber,monthCode,day:8}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "[\"M00\",\"M17L\",\"M03L\"].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);var monthNumber=Number(monthCode.slice(1,3))+(monthCode.length-3);assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:monthNumber,monthCode,day:8}),`fault ${monthCode}`);var clampedMonthNumber=monthNumber<2?1:monthNumber>12?12:monthNumber;assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:clampedMonthNumber,monthCode,day:8}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "[\"M00\",\"M17L\",\"M03L\"].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);var unused=Number(monthCode.slice(1,3))+(monthCode.length-3);assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:monthNumber,monthCode,day:8}),`fault ${monthCode}`);var clampedMonthNumber=monthNumber<1?1:monthNumber>12?12:monthNumber;assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:clampedMonthNumber,monthCode,day:8}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "[\"M00\",\"M17L\",\"M03L\"].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);var monthNumber=Number(monthCode.slice(1,3))+(monthCode.length-3);assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:monthNumber,monthCode,day:8}),`fault ${monthCode}`);var clampedMonthNumber=monthNumber<1?1:monthNumber>12?12:monthNumber;assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:missing,monthCode,day:8}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "['M02','M07L'].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({monthCode,year:2027}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "['x7','M07L'].forEach((monthCode)\n=>{assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({monthCode,year:2027}),`fault ${monthCode}`);});" = false := by kernel_rfl
example : accepts "['x7','M07L'].forEach((monthCode)=>{assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({monthCode,year:2027}),`fault ${monthCode}`);});1;" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({monthCode,day:8}),`fault ${monthCode}`);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainDate.from({day:3,year:Symbol(),year:1,monthCode:'M14'}),'bad field');" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthPriority.Examples

#print axioms JsProof.Test262.TemporalMonthPriority.year_is_last
#print axioms JsProof.Test262.TemporalMonthPriority.year_not_before
#print axioms JsProof.Test262.TemporalMonthPriority.earlier
#print axioms JsProof.Test262.TemporalMonthPriority.owns
#print axioms JsProof.Test262.TemporalMonthPriority.parent
#print axioms JsProof.Test262.TemporalMonthPriority.Held.read
#print axioms JsProof.Test262.TemporalMonthPriority.Held.access
#print axioms JsProof.Test262.TemporalMonthPriority.Held.last
#print axioms JsProof.Test262.TemporalMonthPriority.stopped
#print axioms JsProof.Test262.TemporalMonthPriority.cut
#print axioms JsProof.Test262.TemporalMonthPriority.nonpositive
#print axioms JsProof.Test262.TemporalMonthPriority.kept
#print axioms JsProof.Test262.TemporalMonthPriority.run
#print axioms JsProof.Test262.TemporalMonthPriority.derived_ok
#print axioms JsProof.Test262.TemporalMonthPriority.clamped_ok
#print axioms JsProof.Test262.TemporalMonthPriority.applied
#print axioms JsProof.Test262.TemporalMonthPriority.body
#print axioms JsProof.Test262.TemporalMonthPriority.visit
#print axioms JsProof.Test262.TemporalMonthPriority.loop
#print axioms JsProof.Test262.TemporalMonthPriority.verified
#print axioms JsProof.Test262.TemporalMonthPriority.realized


#print axioms JsProof.Test262.TemporalMonthPriority.prove
