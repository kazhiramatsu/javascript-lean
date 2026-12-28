import Test262RegExpHierarchy
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpHierarchy.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem chain_holder : checked r#"Object.prototype.indicatorK=4;assert.sameValue(RegExp.prototype.indicatorK,4);"# = some true := by kernel_rfl

theorem chain_inherited : checked r#"var r=new RegExp();RegExp.prototype.probeX=8;assert.sameValue(r.probeX,8);"# = some true := by kernel_rfl

theorem chain_function : checked r#"Function.prototype.probeX=33;assert.sameValue(RegExp.probeX,33);"# = some true := by kernel_rfl

theorem chain_root : checked r#"var r=new RegExp();Object.prototype.probeX=23;assert.sameValue(r.probeX,23);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpHierarchy.Controls

#print axioms JsProof.Test262.RegExpHierarchy.Controls.chain_holder
#print axioms JsProof.Test262.RegExpHierarchy.Controls.chain_inherited
#print axioms JsProof.Test262.RegExpHierarchy.Controls.chain_function
#print axioms JsProof.Test262.RegExpHierarchy.Controls.chain_root
