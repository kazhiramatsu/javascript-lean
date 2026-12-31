import Test262TemporalEarlyFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalEarlyFields.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({month:0,year:1234}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:13,day:-77}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDateTime.from({day:1,month:-2,hour:11}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({month:-3,timeZone:\"UTC\",year:2045,day:2}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));assert.throws(RangeError,()=>Temporal.PlainDate.from({month:4,day:0,year:1975}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:4,day:0,year:1975}));assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:13,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:2,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));assert.throws(RangeError,()=>Temporal.PlainDate.from({month:4,day:1,year:1975}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({month:0,year:1234}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));assert(true);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()\n=>Temporal.PlainDate.from({month:-9,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.compare({month:-9,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({nonesuch:-9,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({day:-9,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-0,day:8,year:2022}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDateTime.from({minute:Infinity,day:1}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDateTime.from({day:1,hour:-5}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({month:4,day:999}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainTime.from({day:-1}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({timeZone:\"\",month:-1}));" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.PlainDate.from({month:-9007199254740993}));" = false := by kernel_rfl

end JsProof.Test262.TemporalEarlyFields.Examples


#print axioms JsProof.Test262.TemporalEarlyFields.finite
#print axioms JsProof.Test262.TemporalEarlyFields.offending
#print axioms JsProof.Test262.TemporalEarlyFields.failed
#print axioms JsProof.Test262.TemporalEarlyFields.attempt
#print axioms JsProof.Test262.TemporalEarlyFields.run
#print axioms JsProof.Test262.TemporalEarlyFields.Trace.summary
#print axioms JsProof.Test262.TemporalEarlyFields.verified
#print axioms JsProof.Test262.TemporalEarlyFields.realized
#print axioms JsProof.Test262.TemporalEarlyFields.prove
