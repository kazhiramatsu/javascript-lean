import Test262RegExpBraced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBraced.Ordinary

private def checked (s : String) : Option Bool := do
  let .execute cmd ← line s | none
  return accepts cmd

theorem ordinary : checked r#"assert.compareArray(/\u{201b}/u.exec('A\u201BB'), ['\u201B']);"# = some true := by kernel_rfl
theorem class_interval : checked r#"assert.compareArray(/[\u{10200}-\u{10500}]/u.exec('x\u{10355}'), ['\u{10355}']);"# = some true := by kernel_rfl
theorem legacy_count : checked r#"assert.compareArray(/\u{3}/.exec('a' + 'u'.repeat(4)), ['uuu']);"# = some true := by kernel_rfl
theorem legacy_literal : checked r#"assert.compareArray(/\u{1D}/.exec('u{1D}'), ['u{1D}']);"# = some true := by kernel_rfl
theorem separated : checked r#"assert.sameValue(/\u{d801}\u{DC55}/u.exec('\uD801\uDC55'), null);"# = some true := by kernel_rfl
theorem constructed : checked r#"assert.compareArray(new RegExp("\\u{2065}+", "u").exec("\u2065\u2065"), ["\u2065\u2065"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpBraced.Ordinary.ordinary
#print axioms JsProof.Test262.RegExpBraced.Ordinary.class_interval
#print axioms JsProof.Test262.RegExpBraced.Ordinary.legacy_count
#print axioms JsProof.Test262.RegExpBraced.Ordinary.legacy_literal
#print axioms JsProof.Test262.RegExpBraced.Ordinary.separated
#print axioms JsProof.Test262.RegExpBraced.Ordinary.constructed

end JsProof.Test262.RegExpBraced.Ordinary
