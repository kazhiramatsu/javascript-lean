import Test262IteratorHTMLDDA
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorHTMLDDA.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorHTMLDDA.lexAll s | none
  let c ← IteratorHTMLDDA.parse ts
  return IteratorHTMLDDA.check c

theorem wrong_brand : checked r#"const id=(x)=>x;assert.sameValue([$262.IsHTMLDDA].values().every(id),true);"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"const pick=(x)=>x;let x={};const y={};assert.sameValue([x].values().find(pick),y);"# = some false := by kernel_rfl
theorem wrong_fallback : checked r#"const p=(v)=>v;const h=$262.IsHTMLDDA;assert.sameValue([h].values().find(p),h);"# = some false := by kernel_rfl
theorem wrong_coercion : checked r#"const pick=(v)=>v;assert.sameValue([1].values().find(pick),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorHTMLDDA.Wrong.wrong_brand
#print axioms JsProof.Test262.IteratorHTMLDDA.Wrong.wrong_identity
#print axioms JsProof.Test262.IteratorHTMLDDA.Wrong.wrong_fallback
#print axioms JsProof.Test262.IteratorHTMLDDA.Wrong.wrong_coercion

end JsProof.Test262.IteratorHTMLDDA.Wrong
