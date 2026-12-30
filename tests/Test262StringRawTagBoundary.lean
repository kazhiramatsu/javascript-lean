import Test262StringRawTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawTag.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringRawTag.lexAll s | return false
  return (StringRawTag.parse ts).isSome

theorem excluded_expression : admitted r#"assert.sameValue(String.raw`x${read()}`, "x");
"# = false := by kernel_rfl
theorem excluded_ordinary : admitted r#"assert.sameValue(String.raw(`x`), "x");
"# = false := by kernel_rfl
theorem excluded_marker : admitted r#"assert.sameValue(String.raw "template:head", "x");
"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"assert.sameValue(String.raw`x`, "x", run());
"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(String.raw`x`, "x");
foo();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringRawTag.Boundary.excluded_expression
#print axioms JsProof.Test262.StringRawTag.Boundary.excluded_ordinary
#print axioms JsProof.Test262.StringRawTag.Boundary.excluded_marker
#print axioms JsProof.Test262.StringRawTag.Boundary.excluded_effect
#print axioms JsProof.Test262.StringRawTag.Boundary.excluded_suffix

end JsProof.Test262.StringRawTag.Boundary
