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

theorem loop_clear : checked r#"const matcher = /(?:(?:(?<u>k)|(?<u>l)|m)\k<u>){2}/d;
const found = matcher.exec("kkm");
assert.sameValue(found.indices.groups.u, undefined);
assert.compareArray(Object.keys(found.indices.groups), ["u"]);"# = some true := by kernel_rfl

theorem loop_final : checked r#"const matcher = /(?:(?:(?<u>k)|(?<u>l))\k<u>){2}/d;
const found = matcher.exec("kkll");
assert.compareArray(found.indices.groups.u, [2,3]);"# = some true := by kernel_rfl

theorem loop_retry : checked r#"const matcher = /(?:(?<u>k)|(?<u>kl))\k<u>/d;
const found = matcher.exec("klkl");
assert.compareArray(found.indices.groups.u, [0,2]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGroupView.Controls

#print axioms JsProof.Test262.RegExpGroupView.Controls.loop_clear
#print axioms JsProof.Test262.RegExpGroupView.Controls.loop_final
#print axioms JsProof.Test262.RegExpGroupView.Controls.loop_retry
