import Test262RegExpLexicalMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLexicalMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem empty_fallback : checked r#"let s="ba"; let r=/(a?b??)*/; let m=r.exec(s); assert.sameValue(m[0],s); assert.sameValue(m[1],"a");"# = some true := by kernel_rfl

theorem empty_match : checked r#"const r=/(a?)*?/; const m=r.exec("a"); assert.sameValue(m[0],""); assert.sameValue(m[1],undefined);"# = some true := by kernel_rfl

theorem empty_minimum : checked r#"let r=/(a?)+/; let m=r.exec(""); assert.sameValue(m[1],"");"# = some true := by kernel_rfl

theorem empty_last : checked r#"const r=/(a?b??)*/; const m=r.exec("abb"); assert.sameValue(m[1],"b");"# = some true := by kernel_rfl

theorem empty_cleared : checked r#"let r=/((a)?b)*/; let x=r.exec("abb"); assert.sameValue(x[2],undefined);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLexicalMatch.Controls

#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.empty_fallback
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.empty_match
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.empty_minimum
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.empty_last
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.empty_cleared
