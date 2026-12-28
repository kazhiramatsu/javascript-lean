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

theorem construct_empty : checked r#"var pattern=eval("/"+new RegExp("").source+"/");
assert.sameValue(pattern.test("q"),true,"outcome");
assert(pattern.test(""),"truth");"# = some true := by kernel_rfl

theorem construct_break : checked r#"var pattern=eval("/"+new RegExp("\n").source+"/");
assert.sameValue(pattern.test("\n"),true,"outcome");
assert.sameValue(pattern.test("\\n"),false,"outcome");
assert.sameValue(pattern.test("\r"),false,"outcome");"# = some true := by kernel_rfl

theorem construct_slash : checked r#"var pattern=eval("/"+new RegExp("/").source+"/");
assert(pattern.test("z/"),"truth");
assert(!pattern.test("\\"),"truth");"# = some true := by kernel_rfl

theorem construct_cr : checked r#"var pattern=eval("/"+new RegExp("\r").source+"/");
assert.sameValue(pattern.test("\r"),true,"outcome");
assert.sameValue(pattern.test("\n"),false,"outcome");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpQuote.Controls

#print axioms JsProof.Test262.RegExpQuote.Controls.construct_empty
#print axioms JsProof.Test262.RegExpQuote.Controls.construct_break
#print axioms JsProof.Test262.RegExpQuote.Controls.construct_slash
#print axioms JsProof.Test262.RegExpQuote.Controls.construct_cr
