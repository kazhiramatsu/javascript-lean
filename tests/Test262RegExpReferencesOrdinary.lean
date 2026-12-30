import Test262RegExpReferences
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReferences.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReferences.lexAll s | none
  let c ← RegExpReferences.parse ts
  return RegExpReferences.check c

theorem sequence : checked r#"let {x,y}="qpq".match(/(?<y>q)(?<x>p)\k<y>/u).groups;assert.sameValue(x,"p");assert.sameValue(y,"q");"# = some true := by kernel_rfl
theorem same_prefix : checked r#"assert.compareArray("pqr".match(/(.)(.)/),"pqt".match(/(?<x>.)(?<y>.)/u));"# = some true := by kernel_rfl
theorem vacuous : checked r#"assert.compareArray({z:"not a result"},"up".match(/(?<x>.)(?<y>.)/u).groups);"# = some true := by kernel_rfl
theorem unset : checked r#"assert.sameValue(undefined,/(?<x>p)|(?<y>q)/.exec("p").groups.y);"# = some true := by kernel_rfl
theorem self : checked r#"assert.sameValue("q","qq".match(/(?<y>\k<y>q)q/).groups.y);"# = some true := by kernel_rfl
theorem forward : checked r#"assert.compareArray(["tt","t"],"tt".match(/\k<n>(?<n>t)\k<n>/u));"# = some true := by kernel_rfl
theorem cross : checked r#"assert.compareArray(["qrqr","q","r","q","r"],"qrqr".match(/(.)(?<w>.)(?<v>\1)(\2)/u));"# = some true := by kernel_rfl
theorem dollar : checked r#"assert.compareArray(["qq","q"],/(?<$>q)\1/u.exec("qq"));"# = some true := by kernel_rfl
theorem null_test : checked r#"assert.sameValue(null,/(?<y>x)\k<y>/.exec("xy"));"# = some true := by kernel_rfl
theorem absent : checked r#"assert.sameValue(undefined,/(?<one>r)/.exec("r").groups.missing);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpReferences.Ordinary.sequence
#print axioms JsProof.Test262.RegExpReferences.Ordinary.same_prefix
#print axioms JsProof.Test262.RegExpReferences.Ordinary.vacuous
#print axioms JsProof.Test262.RegExpReferences.Ordinary.unset
#print axioms JsProof.Test262.RegExpReferences.Ordinary.self
#print axioms JsProof.Test262.RegExpReferences.Ordinary.forward
#print axioms JsProof.Test262.RegExpReferences.Ordinary.cross
#print axioms JsProof.Test262.RegExpReferences.Ordinary.dollar
#print axioms JsProof.Test262.RegExpReferences.Ordinary.null_test
#print axioms JsProof.Test262.RegExpReferences.Ordinary.absent

end JsProof.Test262.RegExpReferences.Ordinary
