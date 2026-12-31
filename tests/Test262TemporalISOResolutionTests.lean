import Test262TemporalISOResolution
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalISOResolution.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "assert.throws(TypeError, () => Temporal.PlainDate.from({monthCode:'M41L',day:3}), 'check');assert.throws(TypeError, () => Temporal.PlainDate.from({year:3000000,day:9}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(TypeError, () => Temporal.PlainDateTime.from({hour:29,year:1996,month:4}, {overflow:'reject'}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainMonthDay.from({day:30,monthCode:'M02'}, {overflow:'reject'}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainYearMonth.from({month:3,monthCode:'M04',year:2020}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.ZonedDateTime.from({monthCode:'M00',timeZone:'UTC'}, {overflow:'reject'}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainDate.from({year:2009,day:3,monthCode:'M22'}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainDate.from({year:2009,day:3,monthCode:'M01L'}), 'check');" = true := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainMonthDay.from({day:29,monthCode:'M02'}, {overflow:'reject'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () => Temporal.PlainDate.from({monthCode:'M00',day:2}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainYearMonth.from({monthCode:'M01L'}, {overflow:'reject'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainDateTime.from({hour:29,year:2001,month:2}, {overflow:'reject'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () => Temporal.PlainDate.from({year:2009,day:3,monthCode:'M22'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () => Temporal.PlainDate.from({monthCode:'M41L',day:3}), 'check');assert.throws(TypeError, () => Temporal.PlainDate.from({year:3000000,day:9}), 'check');assert.throws(TypeError, () => Temporal.PlainDateTime.from({hour:29,year:1996,month:4}, {overflow:'reject'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () => Temporal.PlainDateTime.from({hour:29,year:1996,month:4}, {overflow:'reject'}), 'check');1;" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.PlainMonthDay.from({day:30,monthCode:'M02'}, {overflow:'constrain'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(RangeError, () => Temporal.ZonedDateTime.from({monthCode:'M00',calendar:'UTC'}, {overflow:'reject'}), 'check');" = false := by kernel_rfl
example : accepts "assert.throws(TypeError, () => Temporal.PlainDate.from({monthCode:'M41L',day:3}), 'check');assert.throws(TypeError, () => Temporal.PlainDate.from({year:2001,month:3,day:9}), 'check');" = false := by kernel_rfl

end JsProof.Test262.TemporalISOResolution.Examples

#print axioms JsProof.Test262.TemporalISOResolution.cut
#print axioms JsProof.Test262.TemporalISOResolution.malformed_text
#print axioms JsProof.Test262.TemporalISOResolution.resolved
#print axioms JsProof.Test262.TemporalISOResolution.stopped
#print axioms JsProof.Test262.TemporalISOResolution.missing_first
#print axioms JsProof.Test262.TemporalISOResolution.conflict_later
#print axioms JsProof.Test262.TemporalISOResolution.Context.more
#print axioms JsProof.Test262.TemporalISOResolution.witness
#print axioms JsProof.Test262.TemporalISOResolution.options
#print axioms JsProof.Test262.TemporalISOResolution.failure
#print axioms JsProof.Test262.TemporalISOResolution.invoke
#print axioms JsProof.Test262.TemporalISOResolution.verified
#print axioms JsProof.Test262.TemporalISOResolution.realized

#print axioms JsProof.Test262.TemporalISOResolution.prove
