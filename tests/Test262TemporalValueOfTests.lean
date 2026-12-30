import Test262TemporalValueOf
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalValueOf.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs.valueOf());assert.throws(TypeError, () => lhs < rhs);assert.throws(TypeError, () => lhs >= lhs,\"reverse\");assert.sameValue(lhs !== rhs,true);assert.sameValue(rhs === rhs,true);" = true := by kernel_rfl
example : accepts "const a = Temporal.Duration.from(\"P8DT1H\"); assert.throws(TypeError, () => a > a);" = true := by kernel_rfl
example : accepts "const t=new Temporal.Instant(505n);assert.throws(TypeError,()=>t<=t);" = true := by kernel_rfl
example : accepts "const x=Temporal.PlainMonthDay.from(\"2011-05-21\");assert.sameValue(x===x,true);" = true := by kernel_rfl
example : accepts "const dt1again=new Temporal.PlainDateTime(1980,1,13,4,1,6,3,4,2);assert.sameValue(dt1again!==dt1again,false);" = true := by kernel_rfl
example : accepts "const x=Temporal.PlainYearMonth.from(\"1960-02\");assert.sameValue(x!==x,false);" = true := by kernel_rfl
example : accepts "const x=Temporal.PlainTime.from(\"22:08:12.131415161\");assert.sameValue(x===x,true);" = true := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(900n,\"UTC\");assert.sameValue(x===x,true);" = true := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.sameValue(lhs === rhs,true);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.sameValue(lhs !== lhs,true);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs < other);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs.valueOf(0));" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, ()\n=>lhs > rhs);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.sameValue(lhs == rhs, false);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const lhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs.valueOf());" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2007-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs > lhs);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,15,29); assert.throws(TypeError, () => lhs < lhs);" = false := by kernel_rfl
example : accepts "const assert = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs < lhs);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDateTime(2008,2,29); assert.throws(TypeError, () => lhs > lhs);" = false := by kernel_rfl
example : accepts "const lhs = Temporal.PlainDate.from(\"2008-02-29\"); const rhs = new Temporal.PlainDate(2008,2,29); assert.throws(TypeError, () => lhs <= lhs);false;" = false := by kernel_rfl

end JsProof.Test262.TemporalValueOf.Examples

#print axioms JsProof.Test262.TemporalValueOf.Source.converted
#print axioms JsProof.Test262.TemporalValueOf.named_iff
#print axioms JsProof.Test262.TemporalValueOf.Live.keep
#print axioms JsProof.Test262.TemporalValueOf.Example.live
#print axioms JsProof.Test262.TemporalValueOf.Frame.keep
#print axioms JsProof.Test262.TemporalValueOf.Frame.fresh
#print axioms JsProof.Test262.TemporalValueOf.Frame.append
#print axioms JsProof.Test262.TemporalValueOf.Frame.compare
#print axioms JsProof.Test262.TemporalValueOf.locate
#print axioms JsProof.Test262.TemporalValueOf.initialized
#print axioms JsProof.Test262.TemporalValueOf.invoke
#print axioms JsProof.Test262.TemporalValueOf.ordinary
#print axioms JsProof.Test262.TemporalValueOf.left_first
#print axioms JsProof.Test262.TemporalValueOf.order
#print axioms JsProof.Test262.TemporalValueOf.observe
#print axioms JsProof.Test262.TemporalValueOf.trace
#print axioms JsProof.Test262.TemporalValueOf.verified

#print axioms JsProof.Test262.TemporalValueOf.prove
