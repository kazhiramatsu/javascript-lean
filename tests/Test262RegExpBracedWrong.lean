import Test262RegExpBraced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBraced.Wrong

private def checked (s : String) : Option Bool := do
  let .execute cmd ← line s | none
  return accepts cmd

theorem wrong_ordinary : checked r#"assert.sameValue(/\u{201b}/u.exec('A\u201BB'), null);"# = some false := by kernel_rfl
theorem wrong_class : checked r#"assert.compareArray(/[\u{10200}-\u{10500}]/u.exec('x\u{10355}'), ['x']);"# = some false := by kernel_rfl
theorem wrong_count : checked r#"assert.compareArray(/\u{3}/.exec('a' + 'u'.repeat(4)), ['uu']);"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"assert.compareArray(/\u{1D}/.exec('u{1D}'), ['u']);"# = some false := by kernel_rfl
theorem wrong_lead : checked r#"assert.sameValue(/\u{d801}/u.exec('\uD801hi'), null);"# = some false := by kernel_rfl
theorem wrong_constructor : checked r#"assert.compareArray(new RegExp("\\u{2065}+", "u").exec("\u2065\u2065"), ["\u2065"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBraced.Wrong.wrong_ordinary
#print axioms JsProof.Test262.RegExpBraced.Wrong.wrong_class
#print axioms JsProof.Test262.RegExpBraced.Wrong.wrong_count
#print axioms JsProof.Test262.RegExpBraced.Wrong.wrong_identity
#print axioms JsProof.Test262.RegExpBraced.Wrong.wrong_lead
#print axioms JsProof.Test262.RegExpBraced.Wrong.wrong_constructor

end JsProof.Test262.RegExpBraced.Wrong
