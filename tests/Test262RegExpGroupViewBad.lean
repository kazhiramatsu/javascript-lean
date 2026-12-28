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

theorem bad_order : checked r#"const matcher = /(?<x>m)|(?<y>p)(?<x>q)/;
const found = matcher.exec("pq");
assert.compareArray(Object.keys(found.groups), ["y","x"]);"# = some false := by kernel_rfl

theorem bad_previous : checked r#"const matcher = /(?:(?<key>a)|(?<key>b)){2}/d;
const found = matcher.exec("aa");
assert.compareArray(found.indices.groups.key, [0,1]);"# = some false := by kernel_rfl

theorem bad_missing : checked r#"const matcher = /(?<a>r)|(?<b>s)/d;
const found = matcher.exec("r");
assert.compareArray(Object.keys(found.indices.groups), ["a"]);"# = some false := by kernel_rfl

theorem bad_text : checked r#"const matcher = /(?<x>r)|(?<x>s)/;
const found = matcher.exec("s");
assert.sameValue(found.groups.x, "r");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpGroupView.Controls

#print axioms JsProof.Test262.RegExpGroupView.Controls.bad_order
#print axioms JsProof.Test262.RegExpGroupView.Controls.bad_previous
#print axioms JsProof.Test262.RegExpGroupView.Controls.bad_missing
#print axioms JsProof.Test262.RegExpGroupView.Controls.bad_text
