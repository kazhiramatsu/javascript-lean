import Test262StringRawTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawTag.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRawTag.lexAll s | none
  let c ← StringRawTag.parse ts
  return StringRawTag.check c

theorem cooked : checked r#"assert.sameValue(String.raw`\u0043`, "C");
"# = some false := by kernel_rfl
theorem swapped : checked r#"assert.sameValue(String.raw`${3}B${8}`, "8B3");
"# = some false := by kernel_rfl
theorem stale_site : checked r#"assert.sameValue(String.raw`first`, "first");
assert.sameValue(String.raw`second`, "first");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringRawTag.Wrong.cooked
#print axioms JsProof.Test262.StringRawTag.Wrong.swapped
#print axioms JsProof.Test262.StringRawTag.Wrong.stale_site

end JsProof.Test262.StringRawTag.Wrong
