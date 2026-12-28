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

theorem bad_same : checked r#"const x="6";assert.sameValue(RegExp.escape(`A${x}`),`A${x}`,`part ${x}`);"# = some false := by kernel_rfl

theorem bad_split : checked r#"const x="p?";x.split("").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\.${c}`,`part ${c}`);});"# = some false := by kernel_rfl

theorem bad_lone : checked r#"const x="😀";x.split("").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\.${c}`,`part ${c}`);});"# = some false := by kernel_rfl

theorem bad_marker : checked r#"const x="!";for(const c of x){const want=`\\u${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}"# = some false := by kernel_rfl

theorem bad_unescaped : checked r#"const x="&_";for(const c of x){const want=`\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}"# = some false := by kernel_rfl

theorem bad_question : checked r#"const x="!?-";for(const c of x){const want=`\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}"# = some false := by kernel_rfl

theorem bad_space : checked r#"const mark='\u2003'; assert.sameValue(RegExp.escape(mark),'\\x20',`unit \\u2003`);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpEscapeLoop.Controls

#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_same
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_split
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_lone
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_marker
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_unescaped
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_question
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.bad_space
