import Test262StringForm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringForm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem utf_pair : checked r#"assert.sameValue("\uD800\uDFFF".isWellFormed(),true);"# = some true := by kernel_rfl

theorem utf_lone : checked r#"assert.sameValue("\uDBFF".isWellFormed(),false);"# = some true := by kernel_rfl

theorem utf_scan : checked r#"assert.sameValue("\uDC00\uD800\uD800\uDC00\uDBFF".toWellFormed(),"\uFFFD\uFFFD\uD800\uDC00\uFFFD");"# = some true := by kernel_rfl

theorem utf_after : checked r#"assert.sameValue("AB\uDC00CD".toWellFormed(),"AB\uFFFDCD");"# = some true := by kernel_rfl

theorem utf_backwards : checked r#"assert.sameValue("\uDC00\uD800".isWellFormed(),true);"# = some false := by kernel_rfl

theorem utf_both : checked r#"assert.sameValue("\uD834\uDD1E".toWellFormed(),"\uFFFD\uFFFD");"# = some false := by kernel_rfl

theorem utf_tail : checked r#"assert.sameValue("x\uD900".toWellFormed(),"x");"# = some false := by kernel_rfl

end JsProof.Test262.StringForm.Controls

#print axioms JsProof.Test262.StringForm.Controls.utf_pair
#print axioms JsProof.Test262.StringForm.Controls.utf_lone
#print axioms JsProof.Test262.StringForm.Controls.utf_scan
#print axioms JsProof.Test262.StringForm.Controls.utf_after
#print axioms JsProof.Test262.StringForm.Controls.utf_backwards
#print axioms JsProof.Test262.StringForm.Controls.utf_both
#print axioms JsProof.Test262.StringForm.Controls.utf_tail
