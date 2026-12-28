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

theorem normal_sequence : checked r#"new RegExp('',"dy");assert.throws(SyntaxError,()=>new RegExp('',"ydy"),"invalid");new RegExp('',"u");assert.throws(SyntaxError,()=>new RegExp('',"uv"),"invalid");new RegExp('',"v");"# = some true := by kernel_rfl

theorem normal_repeat : checked r#"new RegExp('',"imgyds");assert.throws(SyntaxError,()=>new RegExp('',"igdsymg"),"invalid");"# = some true := by kernel_rfl

theorem normal_unicode : checked r#"new RegExp('',"vysidmg");assert.throws(SyntaxError,()=>new RegExp('',"vu"),"invalid");"# = some true := by kernel_rfl

theorem normal_empty : checked r#"new RegExp('',"");assert.throws(SyntaxError,()=>new RegExp('',"x"),"invalid");"# = some true := by kernel_rfl

theorem normal_escaped : checked r#"new RegExp('',"\x67");assert.throws(SyntaxError,()=>new RegExp('',"\x67ig"),"invalid");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFlagRows.Controls

#print axioms JsProof.Test262.RegExpFlagRows.Controls.normal_sequence
#print axioms JsProof.Test262.RegExpFlagRows.Controls.normal_repeat
#print axioms JsProof.Test262.RegExpFlagRows.Controls.normal_unicode
#print axioms JsProof.Test262.RegExpFlagRows.Controls.normal_empty
#print axioms JsProof.Test262.RegExpFlagRows.Controls.normal_escaped
