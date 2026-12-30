import Test262RegExpDirectional
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectional.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpDirectional.lexAll s | none
  let c ← RegExpDirectional.parse ts
  return RegExpDirectional.check c

theorem flipped_text : checked r#"assert.compareArray("abcq".match(/(?<=(abc))q/),["q","cba"]);"# = some false := by kernel_rfl
theorem left_greedy : checked r#"assert.compareArray("abcq".match(/(?<=([ab]+)([bc]+))q/),["q","ab","c"]);"# = some false := by kernel_rfl
theorem failed_assertion : checked r#"assert.sameValue("az".match(/(?<=a)z/),null);"# = some false := by kernel_rfl
theorem negative_keeps : checked r#"assert.compareArray(/(?<!(a))z/.exec("bz"),["z","a"]);"# = some false := by kernel_rfl
theorem empty_undefined : checked r#"assert.compareArray("x".match(/(?<=())x/),["x",undefined]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDirectional.Wrong.flipped_text
#print axioms JsProof.Test262.RegExpDirectional.Wrong.left_greedy
#print axioms JsProof.Test262.RegExpDirectional.Wrong.failed_assertion
#print axioms JsProof.Test262.RegExpDirectional.Wrong.negative_keeps
#print axioms JsProof.Test262.RegExpDirectional.Wrong.empty_undefined

end JsProof.Test262.RegExpDirectional.Wrong
