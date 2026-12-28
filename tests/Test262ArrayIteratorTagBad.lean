import Test262ArrayIteratorTag
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrayIteratorTag.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_array : checked r#"var first=[][Symbol.iterator]();assert.sameValue('[object Array]',Object.prototype.toString.call(first),'inherited');"# = some false := by kernel_rfl

theorem bad_string : checked r#"var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('String Iterator',proto[Symbol.toStringTag],'own');"# = some false := by kernel_rfl

end JsProof.Test262.ArrayIteratorTag.Controls

#print axioms JsProof.Test262.ArrayIteratorTag.Controls.bad_array
#print axioms JsProof.Test262.ArrayIteratorTag.Controls.bad_string
