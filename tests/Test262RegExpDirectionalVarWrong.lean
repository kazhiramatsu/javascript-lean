import Test262RegExpDirectionalVar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectionalVar.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpDirectionalVar.lexAll s | none
  let c ← RegExpDirectionalVar.parse ts
  return RegExpDirectionalVar.check c

theorem wrong_restart : checked r#"var pattern=/(?<=^(.*))x/g; assert.compareArray(pattern.exec("axbxx"),["x","a"]); assert.compareArray(pattern.exec("axbxx"),["x","a"]);"# = some false := by kernel_rfl
theorem shared_state : checked r#"var first=/a/g; assert.compareArray(first.exec("a"),["a"]); var second=/a/g; assert.sameValue(second.exec("a"),null);"# = some false := by kernel_rfl
theorem wrong_saved : checked r#"var entry="xyz"; assert.compareArray(entry.match(/(?<=(x))y/),["y","z"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDirectionalVar.Wrong.wrong_restart
#print axioms JsProof.Test262.RegExpDirectionalVar.Wrong.shared_state
#print axioms JsProof.Test262.RegExpDirectionalVar.Wrong.wrong_saved

end JsProof.Test262.RegExpDirectionalVar.Wrong
