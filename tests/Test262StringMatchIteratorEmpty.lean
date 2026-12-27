import Test262StringMatchIterator
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMatchIterator.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem empty_no_argument : checked r#"var sample='';assert.compareIterator(sample.matchAll(),[matchValidator([''],0,sample)]);"# = some true := by kernel_rfl

theorem empty_pair : checked r#"var sample='\uD83D\uDE00';assert.compareIterator(sample.matchAll(undefined),[matchValidator([''],0,sample),matchValidator([''],1,sample),matchValidator([''],2,sample)]);"# = some true := by kernel_rfl

theorem empty_both : checked r#"var sample='Q';assert.compareIterator(sample.matchAll(),[matchValidator([''],0,'Q'),matchValidator([''],1,sample)]);"# = some true := by kernel_rfl

theorem empty_skip_surrogate : checked r#"var sample='\uD83D\uDE00';assert.compareIterator(sample.matchAll(),[matchValidator([''],0,sample),matchValidator([''],2,sample)]);"# = some false := by kernel_rfl

theorem empty_missing_last : checked r#"var sample='';assert.compareIterator(sample.matchAll(undefined),[]);"# = some false := by kernel_rfl

theorem empty_wrong_text : checked r#"var sample='A';assert.compareIterator(sample.matchAll(undefined),[matchValidator(['a'],0,sample),matchValidator([''],1,sample)]);"# = some false := by kernel_rfl

end JsProof.Test262.StringMatchIterator.Controls

#print axioms JsProof.Test262.StringMatchIterator.Controls.empty_no_argument
#print axioms JsProof.Test262.StringMatchIterator.Controls.empty_pair
#print axioms JsProof.Test262.StringMatchIterator.Controls.empty_both
#print axioms JsProof.Test262.StringMatchIterator.Controls.empty_skip_surrogate
#print axioms JsProof.Test262.StringMatchIterator.Controls.empty_missing_last
#print axioms JsProof.Test262.StringMatchIterator.Controls.empty_wrong_text
