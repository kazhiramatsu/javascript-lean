import Test262RegexpFlagAccess
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagAccess.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_literal : checked r#"assert.sameValue(/b/gmd.hasIndices,true);"# = some true := by kernel_rfl

theorem direct_instance : checked r#"assert.sameValue(new RegExp('z','dg').global,true);"# = some true := by kernel_rfl

theorem direct_wrong : checked r#"assert.sameValue(/b/iu.unicodeSets,true);"# = some false := by kernel_rfl

theorem direct_indices : checked r#"assert.sameValue(new RegExp('2','id').hasIndices,false);"# = some false := by kernel_rfl

theorem direct_both : checked r#"assert.throws(SyntaxError,function(){new RegExp('q','vu');});"# = some true := by kernel_rfl

theorem direct_repeat : checked r#"assert.throws(SyntaxError,function(){new RegExp('q','mm');});"# = some true := by kernel_rfl

theorem direct_unknown : checked r#"assert.throws(SyntaxError,function(){new RegExp('q','c');});"# = some true := by kernel_rfl

theorem direct_valid : checked r#"assert.throws(SyntaxError,function(){new RegExp('q','gv');});"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagAccess.Controls

#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_literal
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_instance
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_wrong
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_indices
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_both
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_repeat
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_unknown
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.direct_valid
