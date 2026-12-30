import Test262RegExpDirectionalVar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectionalVar.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpDirectionalVar.lexAll s | none
  let c ← RegExpDirectionalVar.parse ts
  return RegExpDirectionalVar.check c

theorem same_object : checked r#"var pattern=/(?<=^(.*))x/g; assert.compareArray(pattern.exec("axbxx"),["x","a"]); assert.compareArray(pattern.exec("axbxx"),["x","axb"]);"# = some true := by kernel_rfl
theorem clear_and_retry : checked r#"var rx=/a/g; assert.compareArray(rx.exec("a"),["a"]); assert.sameValue(rx.exec("a"),null); assert.compareArray(rx.exec("a"),["a"]);"# = some true := by kernel_rfl
theorem aliases_disjoint : checked r#"var first=/b/g; assert.compareArray(first.exec("b"),["b"]); var second=/b/g; assert.compareArray(second.exec("b"),["b"]); assert.sameValue(first.exec("b"),null);"# = some true := by kernel_rfl
theorem saved_text : checked r#"var body="abcd"; assert.compareArray(body.match(/(?<=(ab))c/),["c","ab"]); assert.compareArray(body.match(/(?<=\w)\w/g),["b","c","d"]);"# = some true := by kernel_rfl
theorem sticky : checked r#"var rx=/a/y; assert.sameValue(rx.exec("ba"),null);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpDirectionalVar.Ordinary.same_object
#print axioms JsProof.Test262.RegExpDirectionalVar.Ordinary.clear_and_retry
#print axioms JsProof.Test262.RegExpDirectionalVar.Ordinary.aliases_disjoint
#print axioms JsProof.Test262.RegExpDirectionalVar.Ordinary.saved_text
#print axioms JsProof.Test262.RegExpDirectionalVar.Ordinary.sticky

end JsProof.Test262.RegExpDirectionalVar.Ordinary
