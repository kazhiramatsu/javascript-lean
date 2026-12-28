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

theorem literal_suffix : checked r#"var pattern=eval("/"+/ab{1,2}c$/.source+"/");
assert.sameValue(pattern.test("abbc"),true,"outcome");
assert.sameValue(pattern.test("abcc"),false,"outcome");
assert.sameValue(pattern.test("abc"),true,"outcome");
assert.sameValue(pattern.test("abcdbbc"),false,"outcome");"# = some true := by kernel_rfl

theorem literal_groups : checked r#"var pattern=eval("/"+/(a|b)c/.source+"/");
assert.sameValue(pattern.test("xac"),true,"outcome");
assert.sameValue(pattern.test("ybc"),true,"outcome");
assert(!pattern.test("xx"),"truth");"# = some true := by kernel_rfl

theorem literal_whitespace : checked r#"var pattern=eval("/"+/\s+/.source+"/");
assert.sameValue(pattern.test("\n"),true,"outcome");
assert.sameValue(pattern.test("a"),false,"outcome");"# = some true := by kernel_rfl

theorem literal_slash : checked r#"var pattern=eval("/"+/\//.source+"/");
assert.sameValue(pattern.test("/"),true,"outcome");
assert.sameValue(pattern.test("./"),true,"outcome");
assert.sameValue(pattern.test("~"),false,"outcome");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpQuote.Controls

#print axioms JsProof.Test262.RegExpQuote.Controls.literal_suffix
#print axioms JsProof.Test262.RegExpQuote.Controls.literal_groups
#print axioms JsProof.Test262.RegExpQuote.Controls.literal_whitespace
#print axioms JsProof.Test262.RegExpQuote.Controls.literal_slash
