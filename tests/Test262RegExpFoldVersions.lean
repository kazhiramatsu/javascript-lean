import Test262RegExpFold
import Test262Reflexivity

/-! Paired native observations for local Unicode case folding. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFold.Versions

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem scope_new : checked r#"var p=new RegExp("(?i-:\\u212A)", "u");assert(p.test("k"));assert(!p.test("x"));assert(p.unicode);"# = some true := by kernel_rfl

theorem scope_long : checked r#"var p=new RegExp("(?i-:\\u017F)", "u");assert(p.test("S"));assert(!p.test("x"));assert(p.unicode);"# = some true := by kernel_rfl

theorem scope_reverse : checked r#"var p=new RegExp("(?i-:k)", "u");assert(p.test("\u212a"));assert(!p.test("x"));assert(p.unicode);"# = some true := by kernel_rfl

theorem scope_global : checked r#"var p=new RegExp("\\u212A", "iu");assert(p.test("k"));assert(!p.test("x"));assert(p.unicode);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFold.Versions

#print axioms JsProof.Test262.RegExpFold.Versions.scope_new
#print axioms JsProof.Test262.RegExpFold.Versions.scope_long
#print axioms JsProof.Test262.RegExpFold.Versions.scope_reverse
#print axioms JsProof.Test262.RegExpFold.Versions.scope_global
