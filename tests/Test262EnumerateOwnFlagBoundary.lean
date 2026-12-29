import Test262EnumerateOwnFlag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOwnFlag.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateOwnFlag.lexAll s | return false
  return (EnumerateOwnFlag.parse ts).isSome

theorem excluded_own_shadow : admitted r#"var jar = {}; Object.defineProperties(jar, { key: { value: 9 } }); for (var assert in jar) { if (jar.hasOwnProperty(k)) { assert.notSameValue(k, "key", "unseen"); } }"# = false := by kernel_rfl
theorem excluded_bag_proto : admitted r#"var jar = {}; Object.defineProperties(jar, { __proto__: { value: 9 } }); for (var k in jar) { if (jar.hasOwnProperty(k)) { assert.notSameValue(k, "key", "unseen"); } }"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var seen = false; for (var seen in box) { if (box.hasOwnProperty(seen) && seen === "toy") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(seen);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var seen = false; for (var item in box) { if (box.hasOwnProperty(item) && seen === "toy") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(seen);"# = false := by kernel_rfl
theorem excluded_extra_script : admitted r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var seen = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "toy") { seen = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(seen);seen=false;"# = false := by kernel_rfl
theorem excluded_mutating_body : admitted r#"var jar = {}; Object.defineProperties(jar, { key: { value: 9 } }); for (var k in jar) { jar.key = 4; if (jar.hasOwnProperty(k)) { assert.notSameValue(k, "key", "unseen"); } }"# = false := by kernel_rfl

theorem excluded_assert_marker : admitted r#"var box = {}; Object.defineProperty(box, "toy", { enumerable: true }); var assert = false; for (var item in box) { if (box.hasOwnProperty(item) && item === "toy") { assert = true; } } assert(box.hasOwnProperty("toy"), "created"); assert(assert, 'set by toy');"# = false := by kernel_rfl

theorem excluded_is_enumerable_target : admitted r#"var isEnumerable = {}; Object.defineProperty(isEnumerable, "toy", { enumerable: true }); var seen = false; for (var item in isEnumerable) { if (isEnumerable.hasOwnProperty(item) && item === "toy") { seen = true; } } assert(isEnumerable.hasOwnProperty("toy"), "created"); assert(seen);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_own_shadow
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_bag_proto
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_aliased
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_extra_script
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_mutating_body
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_assert_marker
#print axioms JsProof.Test262.EnumerateOwnFlag.Boundary.excluded_is_enumerable_target

end JsProof.Test262.EnumerateOwnFlag.Boundary
