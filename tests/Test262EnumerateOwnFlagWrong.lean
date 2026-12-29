import Test262EnumerateOwnFlag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOwnFlag.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateOwnFlag.lexAll s | none
  let c ← EnumerateOwnFlag.parse ts
  return EnumerateOwnFlag.check c

theorem unexpected_visible : checked r#"var jar = {}; Object.defineProperties(jar, { key: { enumerable: true } }); for (var k in jar) { if (jar.hasOwnProperty(k)) { assert.notSameValue(k, "key", "unseen"); } }"# = some false := by kernel_rfl
theorem wanted_other : checked r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var seen = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "box") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(seen);"# = some false := by kernel_rfl
theorem omitted_enumerable : checked r#"var box = {}; Object.defineProperty(box, "toy", { value: 4 }); var seen = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "toy") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(seen);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOwnFlag.Wrong.unexpected_visible
#print axioms JsProof.Test262.EnumerateOwnFlag.Wrong.wanted_other
#print axioms JsProof.Test262.EnumerateOwnFlag.Wrong.omitted_enumerable

end JsProof.Test262.EnumerateOwnFlag.Wrong
