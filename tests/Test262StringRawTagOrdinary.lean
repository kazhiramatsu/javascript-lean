import Test262StringRawTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawTag.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRawTag.lexAll s | none
  let c ← StringRawTag.parse ts
  return StringRawTag.check c

theorem spelling : checked r#"assert.sameValue(String.raw`z\x61\u0042`, "z\\x61\\u0042");
"# = some true := by kernel_rfl
theorem two_sites : checked r#"assert.sameValue(String.raw`x${6}y${"!"}`, "x6y!", "atoms");
assert.sameValue(String.raw`ends\``, "ends\\`");
"# = some true := by kernel_rfl
theorem piece_empty : checked r#"assert.sameValue(String.raw`${"x"}${0}`, "x0");
"# = some true := by kernel_rfl
theorem continuation : checked r#"assert.sameValue(String.raw`L\
R`, "L\\\nR");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringRawTag.Ordinary.spelling
#print axioms JsProof.Test262.StringRawTag.Ordinary.two_sites
#print axioms JsProof.Test262.StringRawTag.Ordinary.piece_empty
#print axioms JsProof.Test262.StringRawTag.Ordinary.continuation

end JsProof.Test262.StringRawTag.Ordinary
