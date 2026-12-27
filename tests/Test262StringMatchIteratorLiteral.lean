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

theorem literal_twice : checked r#"var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample),matchValidator(['null'],6,sample)]);"# = some true := by kernel_rfl

theorem literal_absent : checked r#"var sample='NONE';assert.compareIterator(sample.matchAll(null),[]);"# = some true := by kernel_rfl

theorem literal_truncated : checked r#"var sample='nullnull';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample)]);"# = some false := by kernel_rfl

theorem literal_extra : checked r#"var sample='null';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample),matchValidator(['null'],4,sample)]);"# = some false := by kernel_rfl

theorem literal_entries : checked r#"var sample='null';assert.compareIterator(sample.matchAll(null),[matchValidator(['null','null'],0,sample)]);"# = some false := by kernel_rfl

theorem literal_input : checked r#"var sample='null';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,'bad')]);"# = some false := by kernel_rfl

theorem literal_index : checked r#"var sample='_null';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample)]);"# = some false := by kernel_rfl

end JsProof.Test262.StringMatchIterator.Controls

#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_twice
#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_absent
#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_truncated
#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_extra
#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_entries
#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_input
#print axioms JsProof.Test262.StringMatchIterator.Controls.literal_index
