import Test262TemporalCalendarInput
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarInput.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "let arg=\"ISo8601\";const result=new Temporal.PlainDate(2001,2,23,arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);arg=\"\\u0130so8601\";assert.throws(RangeError,()=>new Temporal.PlainDate(2001,2,23,arg),\"bad\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);const arg=\"2004-02-29\";const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);" = true := by kernel_rfl
example : accepts "const arg=\"2004-02-29\";const result=new Temporal.PlainDate(2001,2,23,arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);for(const arg of [\"2024-02\",\"02-01\",\"2024-02-01T23:59:60[u-ca=iso8601]\"]){const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);}" = true := by kernel_rfl
example : accepts "const invalidStrings=[[12n,\"BigInt\"],[Symbol(),\"unique\"],[{},\"untagged\"],[new Temporal.Duration(),\"duration\"]];for(const [arg,description] of invalidStrings){assert.throws(TypeError,()=>new Temporal.PlainDate(2001,2,23,arg),\"bad\");}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);const invalidStrings=[[12n,\"BigInt\"],[Symbol(),\"unique\"],[{},\"untagged\"],[new Temporal.Duration(),\"duration\"]];for(const [arg,description] of invalidStrings){assert.throws(TypeError,()=>instance.withCalendar(arg),\"bad\");}" = true := by kernel_rfl
example : accepts "const invalidStrings=[[\"20000102\",\"compact\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>new Temporal.PlainDate(2001,2,23,arg),\"bad\");}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);const invalidStrings=[[\"2021-01-20[u-ca=bad-cal]\",\"unknown\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.withCalendar(arg),\"bad\");}" = true := by kernel_rfl
example : accepts "const args=[2024,2];const explicit=new Temporal.PlainYearMonth(...args,undefined);assert.sameValue(explicit.calendarId,\"iso8601\");const implicit=new Temporal.PlainYearMonth(...args);assert.sameValue(implicit.calendarId,\"iso8601\");" = true := by kernel_rfl
example : accepts "const args=[2024,2];const explicit=new Temporal.PlainYearMonth(...args,undefined);assert.sameValue(explicit.calendarId,\"iso8601\");const implicit=new Temporal.PlainYearMonth(...args);assert.sameValue(explicit.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const args=[2024,2];const explicit=new Temporal.PlainDate(...args,undefined);assert.sameValue(explicit.calendarId,\"iso8601\");const implicit=new Temporal.PlainDate(...args);assert.sameValue(implicit.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "const args=[2024,2];const explicit=new Temporal.PlainYearMonth(...arg,undefined);assert.sameValue(explicit.calendarId,\"iso8601\");const implicit=new Temporal.PlainYearMonth(...args);assert.sameValue(implicit.calendarId,\"iso8601\");" = false := by kernel_rfl
example : accepts "let arg=\"ISo8601\";const result=new Temporal.PlainDate(2001,2,23,arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);arg=\"\\u0130so8601\";assert.throws(RangeError,()=>new Temporal.PlainDate(2001,2,24,arg),\"bad\");" = false := by kernel_rfl
example : accepts "let arg=\"ISo8601\";const result=new Temporal.PlainDate(2001,2,23,arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);arg=\"\\u0130so8601\";assert.throws(TypeError,()=>new Temporal.PlainDate(2001,2,23,arg),\"bad\");" = false := by kernel_rfl
example : accepts "let arg=\"bad-cal\";const result=new Temporal.PlainDate(2001,2,23,arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);arg=\"\\u0130so8601\";assert.throws(RangeError,()=>new Temporal.PlainDate(2001,2,23,arg),\"bad\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);const invalidStrings=[[\"20000102\",\"compact\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.withCalendar(arg),\"bad\");}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);for(const arg of [\"x-foo\",\"02-01\",\"2024-02-01T23:59:60[u-ca=iso8601]\"]){const result=instance.withCalendar(arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${arg}\"`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);for(const arg of [\"2024-02\",\"02-01\",\"2024-02-01T23:59:60[u-ca=iso8601]\"]){const result=instance.withCalendar(arg);assert.sameValue(result.calendar,\"iso8601\",`Calendar created from string \"${arg}\"`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2001,2,23);const invalidStrings=[[12n,\"BigInt\"],[Symbol(),\"unique\"],[{},\"untagged\"],[new Temporal.Duration(),\"duration\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.withCalendar(arg),\"bad\");}" = false := by kernel_rfl
example : accepts "const arg=\"ISO8601\";const result=new Temporal.PlainDate(2001,2,23,arg);assert.sameValue(result.calendarId,\"iso8601\",`Calendar created from string \"${bad()}\"`);" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarInput.Examples

#print axioms JsProof.Objects.Temporal.CalendarInput.basicDate
#print axioms JsProof.Objects.Temporal.CalendarInput.form
#print axioms JsProof.Objects.Temporal.CalendarInput.clock_success
#print axioms JsProof.Objects.Temporal.CalendarInput.iso
#print axioms JsProof.Objects.Temporal.CalendarInput.denied
#print axioms JsProof.Objects.Temporal.CalendarInput.disjoint
#print axioms JsProof.Test262.TemporalCalendarInput.checked
#print axioms JsProof.Test262.TemporalCalendarInput.Live.more
#print axioms JsProof.Test262.TemporalCalendarInput.Live.caught
#print axioms JsProof.Test262.TemporalCalendarInput.Context.more
#print axioms JsProof.Test262.TemporalCalendarInput.Context.resolved
#print axioms JsProof.Test262.TemporalCalendarInput.Example.live
#print axioms JsProof.Test262.TemporalCalendarInput.prepare
#print axioms JsProof.Test262.TemporalCalendarInput.id_slot
#print axioms JsProof.Test262.TemporalCalendarInput.fresh
#print axioms JsProof.Test262.TemporalCalendarInput.dispatch
#print axioms JsProof.Test262.TemporalCalendarInput.success
#print axioms JsProof.Test262.TemporalCalendarInput.Invalid.later
#print axioms JsProof.Test262.TemporalCalendarInput.invalid
#print axioms JsProof.Test262.TemporalCalendarInput.throws
#print axioms JsProof.Test262.TemporalCalendarInput.evaluate
#print axioms JsProof.Test262.TemporalCalendarInput.rejections
#print axioms JsProof.Test262.TemporalCalendarInput.reassigned
#print axioms JsProof.Test262.TemporalCalendarInput.visit
#print axioms JsProof.Test262.TemporalCalendarInput.results
#print axioms JsProof.Test262.TemporalCalendarInput.split
#print axioms JsProof.Test262.TemporalCalendarInput.missing_default
#print axioms JsProof.Test262.TemporalCalendarInput.unchanged
#print axioms JsProof.Test262.TemporalCalendarInput.spread
#print axioms JsProof.Test262.TemporalCalendarInput.repeated
#print axioms JsProof.Test262.TemporalCalendarInput.run
#print axioms JsProof.Test262.TemporalCalendarInput.verified
#print axioms JsProof.Test262.TemporalCalendarInput.realized


#print axioms JsProof.Test262.TemporalCalendarInput.prove
