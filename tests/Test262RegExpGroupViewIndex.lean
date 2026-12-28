import Test262RegExpGroupView
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpGroupView.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem index_order : checked r#"const matcher = /(?<z>v)|(?<b>u)(?<z>w)/d;
const found = matcher.exec("uw");
assert.compareArray(found.indices.groups.z, [1,2]);
assert.compareArray(Object.keys(found.indices.groups), ["z","b"]);"# = some true := by kernel_rfl

theorem index_equal : checked r#"const matcher = /(?<x>a)(?<y>a)/d;
const found = matcher.exec("aa");
assert.compareArray(found.indices.groups.x, [0,1]);
assert.compareArray(found.indices.groups.y, [1,2]);"# = some true := by kernel_rfl

theorem index_empty : checked r#"const matcher = /(?<x>)(?<z>w)|(?<z>k)/d;
const found = matcher.exec("w");
assert.compareArray(found.indices.groups.x, [0,0]);"# = some true := by kernel_rfl

theorem index_utf16 : checked r#"const matcher = /(?<x>u)|(?<x>v)/d;
const found = matcher.exec("🐝v");
assert.compareArray(found.indices.groups.x, [2,3]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGroupView.Controls

#print axioms JsProof.Test262.RegExpGroupView.Controls.index_order
#print axioms JsProof.Test262.RegExpGroupView.Controls.index_equal
#print axioms JsProof.Test262.RegExpGroupView.Controls.index_empty
#print axioms JsProof.Test262.RegExpGroupView.Controls.index_utf16
