import Test262RegExpEscapeLoop
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpEscapeLoop.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem each_split : checked r#"const x="qA7";x.split("").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\.${c}`,`part ${c}`);});"# = some true := by kernel_rfl

theorem each_empty : checked r#"const x="";x.split("").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\.${c}`,`part ${c}`);});"# = some true := by kernel_rfl

theorem each_identity : checked r#"const x="α_";x.split("").forEach(c => {assert.sameValue(RegExp.escape(`_${c}`),`_${c}`,`part ${c}`);});"# = some true := by kernel_rfl

theorem each_pair : checked r#"const x="🄼";assert.sameValue(RegExp.escape(`.${x}`),`\\.${x}`,`part ${x}`);"# = some true := by kernel_rfl

theorem each_multiline : checked r#"const x="09";x.split("").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\.${c}`,`part ${c}`);});
assert.sameValue(RegExp.escape(`.${x}`),`\\.${x}`,`part ${x}`);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpEscapeLoop.Controls

#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.each_split
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.each_empty
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.each_identity
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.each_pair
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.each_multiline
