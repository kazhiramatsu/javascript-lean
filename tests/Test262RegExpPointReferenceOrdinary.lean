import Test262RegExpPointReference
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPointReference.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpPointReference.lexAll s | none
  let c ← RegExpPointReference.parse ts
  return RegExpPointReference.check c

theorem half_miss : checked r#"assert.sameValue(/x(.+)y\1/u.exec("x\uD83Cy\uD83C\uDF0A"), null);"# = some true := by kernel_rfl
theorem lone_ok : checked r#"assert.compareArray(/x(.+)y\1/u.exec("x\uD83Cy\uD83C"), ["x\uD83Cy\uD83C", "\uD83C"]);"# = some true := by kernel_rfl
theorem both : checked r#"assert.compareArray(/^(.+)\1$/u.exec("\u{1F30A}\u{1F30A}"), ["\u{1F30A}\u{1F30A}", "\u{1F30A}"]);"# = some true := by kernel_rfl
theorem trail : checked r#"assert.compareArray(/x(.+)y\1/u.exec("x\uDF0Ay\uDF0A\uDF0A"), ["x\uDF0Ay\uDF0A", "\uDF0A"]);"# = some true := by kernel_rfl
theorem ten : checked r#"assert.compareArray(/(A)(B)(C)(D)(E)(F)(G)(H)(I)(J)\10/u.exec("ABCDEFGHIJJ"), ["ABCDEFGHIJJ", "A", "B", "C", "D", "E", "F", "G", "H", "I", "J"]);"# = some true := by kernel_rfl
theorem literal_capture : checked r#"assert.compareArray(/(.+)\1/u.exec("abab"), ["abab", "ab"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpPointReference.Ordinary.half_miss
#print axioms JsProof.Test262.RegExpPointReference.Ordinary.lone_ok
#print axioms JsProof.Test262.RegExpPointReference.Ordinary.both
#print axioms JsProof.Test262.RegExpPointReference.Ordinary.trail
#print axioms JsProof.Test262.RegExpPointReference.Ordinary.ten
#print axioms JsProof.Test262.RegExpPointReference.Ordinary.literal_capture

end JsProof.Test262.RegExpPointReference.Ordinary
