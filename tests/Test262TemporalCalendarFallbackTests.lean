import Test262TemporalCalendarFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarFallback.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic]\"));" = true := by kernel_rfl
example : accepts "const calendar=\"islamic-rgsa\";assert.throws(RangeError,()=>Temporal.PlainMonthDay.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainMonthDay.from(\"2011-02-01[u-ca=islamic-rgsa]\"));" = true := by kernel_rfl
example : accepts "const calendar=\"ISLAMIC\";assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"2011-02-01T12:00Z[UTC][u-ca=ISLAMIC]\"));" = true := by kernel_rfl
example : accepts "const calendar=\"iso8601\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=iso8601]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"unknown\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=unknown]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamicc\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamicc]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()\n=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,day}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-31[u-ca=islamic]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()=>Temporal.PlainTime.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic-rgsa]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(TypeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic]\"));" = false := by kernel_rfl
example : accepts "const calendar=\"islamic\";assert.throws(RangeError,()=>Temporal.PlainDate.from({day:6,calendar}));assert.throws(RangeError,()=>Temporal.PlainDate.from(\"2011-02-01[u-ca=islamic]\"));a();" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarFallback.Examples

#print axioms JsProof.Test262.TemporalCalendarFallback.rejects
#print axioms JsProof.Test262.TemporalCalendarFallback.different
#print axioms JsProof.Test262.TemporalCalendarFallback.create
#print axioms JsProof.Test262.TemporalCalendarFallback.attempt

#print axioms JsProof.Test262.TemporalCalendarFallback.verified
#print axioms JsProof.Test262.TemporalCalendarFallback.realized
#print axioms JsProof.Test262.TemporalCalendarFallback.prove
