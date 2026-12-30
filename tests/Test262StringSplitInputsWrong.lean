import Test262StringSplitInputs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitInputs.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitInputs.lexAll s | none
  let c ← StringSplitInputs.parse ts
  return StringSplitInputs.check c

theorem text : checked r#"var data = "aaundefinedbb";
assert.compareArray(data.split(undefined, 1), ['aa']);"# = some false := by kernel_rfl
theorem negative : checked r#"var data = "abc";
assert.compareArray(data.split(undefined, -1), []);"# = some false := by kernel_rfl
theorem literal : checked r#"var data = "b";
assert.compareArray(data.split(data, 0), [data]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitInputs.Wrong.text
#print axioms JsProof.Test262.StringSplitInputs.Wrong.negative
#print axioms JsProof.Test262.StringSplitInputs.Wrong.literal

end JsProof.Test262.StringSplitInputs.Wrong
