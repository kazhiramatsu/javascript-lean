import Test262TemporalCalendarOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarOrder.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2023-01-31\")}), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,0,0,365); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2000-01-01\")}), 1);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); const relativeTo = Temporal.PlainDate.from(\"2024-01-31\"); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo}), 1);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,3); const b = new Temporal.Duration(0,0,0,20); const relativeTo = new Temporal.PlainDate(2020,12,13); assert.sameValue(1, Temporal.Duration.compare(a,b,{relativeTo}));" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,3); const b = new Temporal.Duration(0,0,0,20); const relativeTo = new Temporal.PlainDate(2020,12,13); assert.throws(RangeError, () => { Temporal.Duration.compare(a,b); }); assert.sameValue(1, Temporal.Duration.compare(a,b,{relativeTo}));" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,0,0,365); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"1900-01-01\")}), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,31); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2024-02-10\")}), -1);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(-1); const b = new Temporal.Duration(0,0,0,-365); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2001-01-01\")}), -1);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(1); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"1980-01-01\")}), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,0,365); const b = new Temporal.Duration(1); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2020-04-01\")}), 0);" = true := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,0,0,365); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2000-01-01\")}), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2024-01-31\")}), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); const relativeTo = Temporal.PlainDate.from(\"2023-01-31\"); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo}), 1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,3); const b = new Temporal.Duration(0,0,0,20); const relativeTo = new Temporal.PlainDate(2020,12,13); assert.sameValue(-1, Temporal.Duration.compare(a,b,{relativeTo}));" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo}), 1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); const relativeTo = new Temporal.PlainDate(2017,2,1); const relativeTo = Temporal.PlainDate.from(\"2024-01-31\"); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo}), 1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,0,0,365); assert.sameValue(Temporal.Duration.compare(a,b,{relative:  Temporal.PlainDate.from(\"2000-01-01\")}), 1);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2023-04-31\")}), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); assert.sameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2023-01-31garbage\")}), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,3); const b = new Temporal.Duration(0,0,0,20); const relativeTo = new Temporal.PlainTime(2020,12,13); assert.sameValue(1, Temporal.Duration.compare(a,b,{relativeTo}));" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,0,3); const b = new Temporal.Duration(0,0,0,20); const relativeTo = new Temporal.PlainDate(2020,12,13); assert.sameValue(1, Temporal.Duration.compare(a,b,{relativeTo, day: 3}));" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(0,1); const b = new Temporal.Duration(0,0,0,28); assert.notSameValue(Temporal.Duration.compare(a,b,{relativeTo: Temporal.PlainDate.from(\"2023-01-31\")}), 0);" = false := by kernel_rfl
example : accepts "const a = new Temporal.Duration(1); const b = new Temporal.Duration(0,0,0,365); assert.sameValue(Temporal.Duration.compare(b,a,{relativeTo: Temporal.PlainDate.from(\"2000-01-01\")}), 1);" = false := by kernel_rfl
example : accepts "const assert = new Temporal.Duration(0,0,3); const b = new Temporal.Duration(0,0,0,20); const relativeTo = new Temporal.PlainDate(2020,12,13); assert.sameValue(1, Temporal.Duration.compare(a,b,{relativeTo}));" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarOrder.Examples

#print axioms JsProof.Objects.Temporal.CalendarOrder.applied
#print axioms JsProof.Objects.Temporal.CalendarOrder.counted
#print axioms JsProof.Objects.Temporal.CalendarOrder.summed
#print axioms JsProof.Objects.Temporal.CalendarOrder.compared
#print axioms JsProof.Test262.TemporalCalendarOrder.Ready.keep
#print axioms JsProof.Test262.TemporalCalendarOrder.exampleHeap
#print axioms JsProof.Test262.TemporalCalendarOrder.meaning
#print axioms JsProof.Test262.TemporalCalendarOrder.build
#print axioms JsProof.Test262.TemporalCalendarOrder.Available.more
#print axioms JsProof.Test262.TemporalCalendarOrder.source
#print axioms JsProof.Test262.TemporalCalendarOrder.argument
#print axioms JsProof.Test262.TemporalCalendarOrder.selectSome
#print axioms JsProof.Test262.TemporalCalendarOrder.inputs
#print axioms JsProof.Test262.TemporalCalendarOrder.compare
#print axioms JsProof.Test262.TemporalCalendarOrder.swappable
#print axioms JsProof.Test262.TemporalCalendarOrder.observe
#print axioms JsProof.Test262.TemporalCalendarOrder.runs
#print axioms JsProof.Test262.TemporalCalendarOrder.verified

#print axioms JsProof.Test262.TemporalCalendarOrder.prove
