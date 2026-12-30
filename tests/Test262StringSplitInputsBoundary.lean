import Test262StringSplitInputs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitInputs.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitInputs.lexAll s | return false
  return (StringSplitInputs.parse ts).isSome

theorem excluded_alias : admitted r#"var data = "";
assert.compareArray(bad.split(undefined, -3), [data]);"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"var undefined = "";
assert.compareArray(undefined.split(undefined, -3), [undefined]);"# = false := by kernel_rfl
theorem excluded_unresolved : admitted r#"var data = "";
assert.compareArray(data.split(undefined, -3), [absent]);"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"var data = "pq";
assert.compareArray(data.split('', 2), ['p',,'q']);"# = false := by kernel_rfl
theorem excluded_nonfinite : admitted r#"var data = "";
assert.compareArray(data.split(undefined, NaN), [data]);"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"var data = "";
assert.compareArray(data.split(undefined, 9007199254740992), [data]);"# = false := by kernel_rfl
theorem excluded_negative_zero : admitted r#"var data = "";
assert.compareArray(data.split(undefined, -0), [data]);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var data = "";
assert.compareArray(data.split(undefined, -3), [data]); data = 'bad';"# = false := by kernel_rfl
theorem excluded_mixed : admitted r#"let data = "";
assert.compareArray(data.split(undefined, -3), [data]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_alias
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_reserved
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_unresolved
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_hole
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_nonfinite
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_unsafe
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_negative_zero
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringSplitInputs.Boundary.excluded_mixed

end JsProof.Test262.StringSplitInputs.Boundary
