import Test262IteratorHTMLDDA
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorHTMLDDA.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorHTMLDDA.lexAll s | none
  let c ← IteratorHTMLDDA.parse ts
  return IteratorHTMLDDA.check c

theorem branded_calls : checked r#"const id=(x)=>x;let h=$262.IsHTMLDDA;assert.sameValue([h].values().find(id),undefined);assert.sameValue([$262.IsHTMLDDA].values().some(id),false);"# = some true := by kernel_rfl
theorem retain_original : checked r#"const keep=(v)=>v;const item={};let alias=item;assert.sameValue([item].values().find(keep),alias);assert.sameValue([[]].values().every(keep),true);"# = some true := by kernel_rfl
theorem falsy_forms : checked r#"const id=(v)=>v;assert.sameValue([0n].values().find(id),undefined);assert.sameValue([-0].values().every(id),false);assert.sameValue([NaN].values().some(id),false);"# = some true := by kernel_rfl
theorem owned_array : checked r#"const id=(p)=>p;let holder=[];assert.sameValue([holder].values().find(id),holder);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorHTMLDDA.Ordinary.branded_calls
#print axioms JsProof.Test262.IteratorHTMLDDA.Ordinary.retain_original
#print axioms JsProof.Test262.IteratorHTMLDDA.Ordinary.falsy_forms
#print axioms JsProof.Test262.IteratorHTMLDDA.Ordinary.owned_array

end JsProof.Test262.IteratorHTMLDDA.Ordinary
