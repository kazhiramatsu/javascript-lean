import Test262RegExpPointReference
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPointReference.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpPointReference.lexAll s | none
  let c ← RegExpPointReference.parse ts
  return RegExpPointReference.check c

theorem partial_pair : checked r#"assert.compareArray(/x(.+)y\1/u.exec("x\uD83Cy\uD83C\uDF0A"), ["x\uD83Cy\uD83C", "\uD83C"]);"# = some false := by kernel_rfl
theorem one_unit : checked r#"assert.compareArray(/^(.+)\1$/u.exec("\u{1F30A}\u{1F30A}"), ["\u{1F30A}\u{1F30A}", "\uD83C"]);"# = some false := by kernel_rfl
theorem lost : checked r#"assert.sameValue(/x(.+)y\1/u.exec("x\uD83Cy\uD83C"), null);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPointReference.Wrong.partial_pair
#print axioms JsProof.Test262.RegExpPointReference.Wrong.one_unit
#print axioms JsProof.Test262.RegExpPointReference.Wrong.lost

end JsProof.Test262.RegExpPointReference.Wrong
