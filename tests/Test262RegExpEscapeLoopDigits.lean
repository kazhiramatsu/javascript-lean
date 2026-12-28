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

theorem hex_space : checked r#"const mark='\u2003'; assert.sameValue(RegExp.escape(mark),'\\u2003',`unit \\u2003`);"# = some true := by kernel_rfl

theorem hex_digit : checked r#"const x="!@-";for(const c of x){const want=`\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}"# = some true := by kernel_rfl

theorem hex_initial : checked r#"const x="&Q";for(const c of x){const want=`\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}"# = some true := by kernel_rfl

theorem hex_high : checked r#"const x=" ";for(const c of x){const want=`\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}"# = some true := by kernel_rfl

theorem hex_combine : checked r#"const x="-#`";for(const c of x){const want=`\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}
assert.sameValue(RegExp.escape(x),'\\x2d\\x23\\x60');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpEscapeLoop.Controls

#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.hex_space
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.hex_digit
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.hex_initial
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.hex_high
#print axioms JsProof.Test262.RegExpEscapeLoop.Controls.hex_combine
