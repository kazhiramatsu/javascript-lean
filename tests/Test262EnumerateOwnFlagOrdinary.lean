import Test262EnumerateOwnFlag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOwnFlag.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateOwnFlag.lexAll s | none
  let c ← EnumerateOwnFlag.parse ts
  return EnumerateOwnFlag.check c

theorem hidden_own : checked r#"var jar = {}; Object.defineProperties(jar, { key: { value: 9 } }); for (var k in jar) { if (jar.hasOwnProperty(k)) { assert.notSameValue(k, "key", "unseen"); } }"# = some true := by kernel_rfl
theorem seen_own : checked r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var seen = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "toy") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(seen);"# = some true := by kernel_rfl
theorem present_hidden : checked r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: false }); var seen = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "toy") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(!seen);"# = some true := by kernel_rfl

theorem local_marker : checked r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var isEnumerable = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "toy") { isEnumerable = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(isEnumerable, 'set by toy');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOwnFlag.Ordinary.hidden_own
#print axioms JsProof.Test262.EnumerateOwnFlag.Ordinary.seen_own
#print axioms JsProof.Test262.EnumerateOwnFlag.Ordinary.present_hidden
#print axioms JsProof.Test262.EnumerateOwnFlag.Ordinary.local_marker

end JsProof.Test262.EnumerateOwnFlag.Ordinary
