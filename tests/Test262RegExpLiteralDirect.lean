import Test262RegExpLiteral
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLiteral.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_omitted : checked r#"var s = /e+/.exec()[0]; assert.sameValue(s,"e");"# = some true := by kernel_rfl

theorem direct_boolean : checked r#"var q=/X./i.test("x"); assert(!q,"end");"# = some true := by kernel_rfl

theorem direct_bound : checked r#"var sample="ab"; var out=/b/.exec(sample); assert.sameValue(out.input,sample);"# = some true := by kernel_rfl

theorem direct_marker : checked r#"var s="abcdef"; assert.sameValue(/d/.exec(s).index,3);"# = some true := by kernel_rfl

theorem direct_defined : checked r#"var q= /x/.exec("x"); assert.notSameValue(q,null);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLiteral.Controls

#print axioms JsProof.Test262.RegExpLiteral.Controls.direct_omitted
#print axioms JsProof.Test262.RegExpLiteral.Controls.direct_boolean
#print axioms JsProof.Test262.RegExpLiteral.Controls.direct_bound
#print axioms JsProof.Test262.RegExpLiteral.Controls.direct_marker
#print axioms JsProof.Test262.RegExpLiteral.Controls.direct_defined
