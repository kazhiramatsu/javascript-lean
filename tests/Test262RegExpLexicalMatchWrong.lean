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

theorem wrong_progress : checked r#"let r=/(a?b??)*/; let m=r.exec("b"); assert.sameValue(m[0],"");"# = some false := by kernel_rfl

theorem wrong_capture : checked r#"const r=/(a?)*/; const m=r.exec(""); assert.sameValue(m[1],"");"# = some false := by kernel_rfl

theorem wrong_cursor : checked r#"let r=/a/g; let copy=r; let m=copy.exec("a"); assert.sameValue(r.lastIndex,0);"# = some false := by kernel_rfl

theorem wrong_object : checked r#"let r=/x/; let a=r.exec("x"); let b=r.exec("x"); assert.sameValue(a,b);"# = some false := by kernel_rfl

theorem wrong_alias : checked r#"const r=/x/; const a=r.exec("x"); const b=a; assert.notSameValue(a,b);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLexicalMatch.Controls

#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.wrong_progress
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.wrong_capture
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.wrong_cursor
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.wrong_object
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.wrong_alias
