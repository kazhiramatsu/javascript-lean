import Test262TemporalAnchorRequired
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalAnchorRequired.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const d = new Temporal.Duration(0,0,1); assert.throws(RangeError, () => d.round({largestUnit:\"minute\"}));" = true := by kernel_rfl
example : accepts "const d2 = new Temporal.Duration(0,0,0,2); assert.throws(RangeError, () => d2.round({smallestUnit:\"weeks\"})); assert.throws(RangeError, () => d2.round(\"months\"));" = true := by kernel_rfl
example : accepts "const d = new Temporal.Duration(-3); assert.throws(RangeError, () => d.round({largestUnit:\"minute\"})); assert.throws(RangeError, () => d.round(\"months\")); assert.throws(RangeError, () => d.round({smallestUnit:\"days\"}));" = true := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0,0,0,1); assert.throws(RangeError, () => d.round(\"year\")); assert.throws(RangeError, () => d.round({smallestUnit:\"month\"}));" = true := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0); assert.throws(RangeError, () => d.round({largestUnit:\"years\"}));" = true := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0,0,0,5); assert.throws(RangeError, () => d.round({largestUnit:\"minute\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0,0,0,1); assert.throws(RangeError, () => d.round(\"days\"));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0,0,0,2); assert.throws(RangeError, () => d.round({smallestUnit:\"weeks\"})); assert.throws(RangeError, () => d.round({largestUnit:\"minute\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0); assert.throws(RangeError, () => d.round({largestUnit:\"minute\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(1); assert.throws(RangeError, () => d.round(\"auto\"));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(1); assert.throws(RangeError, () => d.round({largestUnit:\"auto\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(1); assert.throws(RangeError, () => d.round({smallestUnit:\"weekday\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(1); assert.throws(RangeError, () => d.round({relativeTo:\"weeks\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(1); assert.throws(RangeError, () => d.round({smallestUnit:\"day\",largestUnit:\"week\"}));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(1); " = false := by kernel_rfl
example : accepts "const d2 = new Temporal.Duration(0,0,0,2); assert.throws(RangeError, () => d.round({smallestUnit:\"weeks\"})); assert.throws(RangeError, () => d2.round(\"months\"));" = false := by kernel_rfl
example : accepts "const d = new Temporal.Duration(0,0,1); assert.throws(RangeError, ()\n=> d.round({largestUnit:\"minute\"}));" = false := by kernel_rfl
example : accepts "const d2 = new Temporal.Duration(0,0,0,2); assert.throws(TypeError, () => d2.round({smallestUnit:\"weeks\"})); assert.throws(RangeError, () => d2.round(\"months\"));" = false := by kernel_rfl
example : accepts "const d2 = new Temporal.Duration(0,0,0,2); assert.throws(RangeError, () => d2.round({smallestUnit:\"weeks\"})); assert.throws(RangeError, () => d2.round(\"months\"));;" = false := by kernel_rfl

end JsProof.Test262.TemporalAnchorRequired.Examples

#print axioms JsProof.Objects.Temporal.AnchorRequired.ordered
#print axioms JsProof.Objects.Temporal.AnchorRequired.increment
#print axioms JsProof.Objects.Temporal.AnchorRequired.required
#print axioms JsProof.Objects.Temporal.AnchorRequired.sameText
#print axioms JsProof.Objects.Temporal.AnchorRequired.exact_guard
#print axioms JsProof.Test262.TemporalAnchorRequired.walkSmall
#print axioms JsProof.Test262.TemporalAnchorRequired.prepare

#print axioms JsProof.Test262.TemporalAnchorRequired.attempt
#print axioms JsProof.Test262.TemporalAnchorRequired.sequence
#print axioms JsProof.Test262.TemporalAnchorRequired.verified
#print axioms JsProof.Test262.TemporalAnchorRequired.prove
