import Test262TemporalMonthOverflow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthOverflow.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const maxYear=new Temporal.PlainDate(275759,10,31);const duration=new Temporal.Duration(3,9,2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271820,5,1);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = true := by kernel_rfl
example : accepts "const minYear=new Temporal.PlainDateTime(-271821,4,20,11);const duration=new Temporal.Duration(0,81,3);assert.throws(RangeError,()=>minYear.subtract(duration));const maxYear=new Temporal.PlainDateTime(275760,2,3,14);assert.throws(RangeError,()=>maxYear.subtract(duration.negated()));" = true := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainYearMonth(2000,11);const duration=new Temporal.Duration(0,0,1);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainYearMonth(1999,12);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = true := by kernel_rfl
example : accepts "const minYearMonth=new Temporal.PlainYearMonth(-271821,4);const blank=new Temporal.Duration(0);assert.throws(RangeError,()=>minYearMonth.subtract(blank));" = true := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275760,9,13,23);const duration=new Temporal.Duration(0,0,0,1);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDateTime(-271821,4,19,0,1);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = true := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275760,9,13);const duration=new Temporal.Duration(0,0,0,0,25);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271821,4,19);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = true := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(2020,10,31);const duration=new Temporal.Duration(3,9,2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271820,5,1);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275759,10,31);const duration=new Temporal.Duration(3,9,2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271820,5,1);assert.throws(RangeError,()=>minYear.add(duration));" = false := by kernel_rfl
example : accepts "const minYear=new Temporal.PlainDateTime(-271821,4,20,11);const duration=new Temporal.Duration(0,1);assert.throws(RangeError,()=>minYear.subtract(duration));const maxYear=new Temporal.PlainDateTime(275760,2,3,14);assert.throws(RangeError,()=>maxYear.subtract(duration.negated()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainYearMonth(2000,11);const duration=new Temporal.Duration(0,9);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainYearMonth(1999,12);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "const minYearMonth=new Temporal.PlainYearMonth(-271821,5);const blank=new Temporal.Duration(0);assert.throws(RangeError,()=>minYearMonth.subtract(blank));" = false := by kernel_rfl
example : accepts "const minYearMonth=new Temporal.PlainYearMonth(-271821,4);const blank=new Temporal.Duration(0);assert.throws(TypeError,()=>minYearMonth.subtract(blank));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275760,9,13,23);const duration=new Temporal.Duration(0,0,0,1);assert.throws(RangeError,()=>maxYear.subtract(duration));const minYear=new Temporal.PlainDateTime(-271821,4,19,0,1);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275760,9,13);const duration=new Temporal.Duration(0,0,0,0,23);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271821,4,19);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275759,10,31);const duration=new Temporal.Duration(3,9,2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271820,5,1);assert.throws(RangeError,()=>maxYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275759,10,31);const duration=new Temporal.Duration(3,-9,2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.PlainDate(-271820,5,1);assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthOverflow.Examples

#print axioms JsProof.Objects.Temporal.MonthOverflow.excluded
#print axioms JsProof.Objects.Temporal.MonthOverflow.past
#print axioms JsProof.Objects.Temporal.MonthOverflow.failed
#print axioms JsProof.Test262.TemporalMonthOverflow.tested
#print axioms JsProof.Test262.TemporalMonthOverflow.Live.keep
#print axioms JsProof.Test262.TemporalMonthOverflow.witness
#print axioms JsProof.Test262.TemporalMonthOverflow.Stored.keep
#print axioms JsProof.Test262.TemporalMonthOverflow.init
#print axioms JsProof.Test262.TemporalMonthOverflow.negate
#print axioms JsProof.Test262.TemporalMonthOverflow.lookup
#print axioms JsProof.Test262.TemporalMonthOverflow.omitted
#print axioms JsProof.Test262.TemporalMonthOverflow.invoke
#print axioms JsProof.Test262.TemporalMonthOverflow.define
#print axioms JsProof.Test262.TemporalMonthOverflow.follow
#print axioms JsProof.Test262.TemporalMonthOverflow.verified
#print axioms JsProof.Test262.TemporalMonthOverflow.realized
#print axioms JsProof.Test262.TemporalMonthOverflow.prove
