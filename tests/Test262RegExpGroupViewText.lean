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

theorem text_overwrite : checked r#"const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;
const found = matcher.exec("uw");
assert.sameValue(found.groups.q, "w");
assert.compareArray(Object.keys(found.groups), ["q","r"]);"# = some true := by kernel_rfl

theorem text_absent : checked r#"const matcher = /(?<q>v)|(?<r>u)(?<q>w)/;
const found = matcher.exec("v");
assert.sameValue(found.groups.r, undefined);
assert.compareArray(Object.keys(found.groups), ["q","r"]);"# = some true := by kernel_rfl

theorem text_twice : checked r#"const matcher = /(?<z>k)|(?<z>j)/;
const found = matcher.exec("j");
assert.sameValue(found.groups.z, "j");
const again = matcher.exec("k"); assert.sameValue(again.groups.z, "k");"# = some true := by kernel_rfl

theorem text_proto : checked r#"const matcher = /(?<__proto__>j)|(?<__proto__>k)/;
const found = matcher.exec("k");
assert.sameValue(found.groups.__proto__, "k");
assert.compareArray(Object.keys(found.groups), ["__proto__"]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGroupView.Controls

#print axioms JsProof.Test262.RegExpGroupView.Controls.text_overwrite
#print axioms JsProof.Test262.RegExpGroupView.Controls.text_absent
#print axioms JsProof.Test262.RegExpGroupView.Controls.text_twice
#print axioms JsProof.Test262.RegExpGroupView.Controls.text_proto
