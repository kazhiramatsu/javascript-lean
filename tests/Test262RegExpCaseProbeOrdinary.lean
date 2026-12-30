import Test262RegExpCaseProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseProbe.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaseProbe.lexAll s | none
  let c ← RegExpCaseProbe.parse ts
  return RegExpCaseProbe.check c

theorem both : checked r#"var edition = 16; var memo = "case";
assert.sameValue(/(\u017F)/i.test("S"),false);
assert.sameValue(/(\u017F)+/ui.test("S"),true);
assert.sameValue(/(\u03A3)/i.test("\u03c2"),true);
assert.sameValue(/(\u039c)+/.test("\xb5"),false);
assert.sameValue(/(\u039c)+/i.test("\xb5"),true);
assert.sameValue(/(\xdf)+/iu.test("\u1e9e"),true);"# = some true := by kernel_rfl
theorem ascii : checked r#"assert.sameValue(/(\x69)+/i.test("\u0131"),false); assert.sameValue(/k/ui.test("\u212a"),true);"# = some true := by kernel_rfl
theorem large : checked r#"assert.sameValue(/(\u1e9e)/i.test("\xdf"),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseProbe.Ordinary.both
#print axioms JsProof.Test262.RegExpCaseProbe.Ordinary.ascii
#print axioms JsProof.Test262.RegExpCaseProbe.Ordinary.large

end JsProof.Test262.RegExpCaseProbe.Ordinary
