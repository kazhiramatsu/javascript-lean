import Test262IteratorHTMLDDA
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorHTMLDDA.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorHTMLDDA.lexAll s | return false
  return (IteratorHTMLDDA.parse ts).isSome

theorem excluded_newline : admitted r#"const fn=(x)/*
*/=>x;assert.sameValue([1].values().find(fn),1);"# = false := by kernel_rfl
theorem excluded_split_big : admitted r#"const fn=(x)=>x;assert.sameValue([0 n].values().some(fn),false);"# = false := by kernel_rfl
theorem excluded_malformed_big : admitted r#"const fn=(x)=>x;assert.sameValue([0nx].values().some(fn),false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const fn=(x)=>x; const NaN=1;assert.sameValue([NaN].values().some(fn),true);"# = false := by kernel_rfl
theorem excluded_before_bind : admitted r#"const fn=(x)=>x;assert.sameValue([y].values().every(fn),true);let y=[];"# = false := by kernel_rfl
theorem excluded_substituted : admitted r#"const fn=(x)=>y;assert.sameValue([1].values().some(fn),true);"# = false := by kernel_rfl
theorem excluded_other_function : admitted r#"const fn=(x)=>x;assert.sameValue([1].values().every(other),true);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"const fn=(x)=>x;let a=1;const a=$262.IsHTMLDDA;assert.sameValue([a].values().some(fn),false);"# = false := by kernel_rfl
theorem excluded_other_method : admitted r#"const fn=(x)=>x;assert.sameValue([1].values().forEach(fn),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_split_big
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_malformed_big
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_before_bind
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_substituted
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_other_function
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_duplicate
#print axioms JsProof.Test262.IteratorHTMLDDA.Boundary.excluded_other_method

end JsProof.Test262.IteratorHTMLDDA.Boundary
