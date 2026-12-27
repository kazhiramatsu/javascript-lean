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

theorem strip_start : checked r#"assert.sameValue(" \u3000X\t".trimStart(),"X\t");"# = some true := by kernel_rfl

theorem strip_end : checked r#"assert.sameValue("\rX \u3000".trimEnd(),"\rX");"# = some true := by kernel_rfl

theorem strip_empty : checked r#"assert.sameValue("\u2028\u2029\uFEFF\t".trim(),"");"# = some true := by kernel_rfl

theorem strip_preserved : checked r#"assert.sameValue("\u0085Z\u200B".trim(),"\u0085Z\u200B");"# = some true := by kernel_rfl

theorem strip_asi : checked r#"var s=' x y ' 
assert.sameValue(s.trim(),'x y');"# = some true := by kernel_rfl

theorem strip_alias : checked r#"var clean=String.prototype.trimEnd
assert.sameValue(clean.call(-0),'0');"# = some true := by kernel_rfl

theorem strip_wrong_left : checked r#"assert.sameValue("\tX ".trimStart(),"X");"# = some false := by kernel_rfl

theorem strip_wrong_right : checked r#"assert.sameValue("\tX ".trimEnd(),"X");"# = some false := by kernel_rfl

theorem strip_removed_modern : checked r#"assert.sameValue("\u180E".trim(),"");"# = some false := by kernel_rfl

end JsProof.Test262.StringForm.Controls

#print axioms JsProof.Test262.StringForm.Controls.strip_start
#print axioms JsProof.Test262.StringForm.Controls.strip_end
#print axioms JsProof.Test262.StringForm.Controls.strip_empty
#print axioms JsProof.Test262.StringForm.Controls.strip_preserved
#print axioms JsProof.Test262.StringForm.Controls.strip_asi
#print axioms JsProof.Test262.StringForm.Controls.strip_alias
#print axioms JsProof.Test262.StringForm.Controls.strip_wrong_left
#print axioms JsProof.Test262.StringForm.Controls.strip_wrong_right
#print axioms JsProof.Test262.StringForm.Controls.strip_removed_modern
