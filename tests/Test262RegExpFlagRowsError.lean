import Test262RegExpFlagRows
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFlagRows.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem error_unique : checked r#"assert.throws(SyntaxError,()=>new RegExp('',"gim"),"invalid");"# = some false := by kernel_rfl

theorem error_flags : checked r#"new RegExp('',"iv");assert.throws(SyntaxError,()=>new RegExp('',"iu"),"invalid");"# = some false := by kernel_rfl

theorem error_progress : checked r#"assert.throws(SyntaxError,()=>new RegExp('',"dyd"),"invalid");new RegExp('',"s");assert.throws(SyntaxError,()=>new RegExp('',"ds"),"invalid");"# = some false := by kernel_rfl

theorem error_absent : checked r#"assert.throws(SyntaxError,()=>new RegExp('',""),"invalid");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpFlagRows.Controls

#print axioms JsProof.Test262.RegExpFlagRows.Controls.error_unique
#print axioms JsProof.Test262.RegExpFlagRows.Controls.error_flags
#print axioms JsProof.Test262.RegExpFlagRows.Controls.error_progress
#print axioms JsProof.Test262.RegExpFlagRows.Controls.error_absent
