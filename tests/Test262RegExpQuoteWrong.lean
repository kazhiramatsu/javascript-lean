import Test262RegExpQuote
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpQuote.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_empty : checked r#"var pattern=eval("/"+new RegExp("").source+"/");
assert.sameValue(pattern.test("x"),false,"outcome");"# = some false := by kernel_rfl

theorem wrong_slash : checked r#"var pattern=eval("/"+new RegExp("/").source+"/");
assert(pattern.test("\\"),"truth");"# = some false := by kernel_rfl

theorem wrong_repeat : checked r#"var pattern=eval("/"+/ab{2}/.source+"/");
assert.sameValue(pattern.test("ab"),true,"outcome");"# = some false := by kernel_rfl

theorem wrong_line : checked r#"var pattern=eval("/"+new RegExp("\n").source+"/");
assert.sameValue(pattern.test("n"),true,"outcome");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpQuote.Controls

#print axioms JsProof.Test262.RegExpQuote.Controls.wrong_empty
#print axioms JsProof.Test262.RegExpQuote.Controls.wrong_slash
#print axioms JsProof.Test262.RegExpQuote.Controls.wrong_repeat
#print axioms JsProof.Test262.RegExpQuote.Controls.wrong_line
