import Test262IteratorLineage
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IteratorLineage.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem same_text : checked r#"var owner=Object.getPrototypeOf('xy'[Symbol.iterator]());var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');"# = some true := by kernel_rfl

theorem same_box : checked r#"var owner=Object.getPrototypeOf(new String()[Symbol.iterator]());var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');"# = some true := by kernel_rfl

theorem same_regexp : checked r#"var owner=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');"# = some true := by kernel_rfl

end JsProof.Test262.IteratorLineage.Controls

#print axioms JsProof.Test262.IteratorLineage.Controls.same_text
#print axioms JsProof.Test262.IteratorLineage.Controls.same_box
#print axioms JsProof.Test262.IteratorLineage.Controls.same_regexp
