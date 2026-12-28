import Test262RegExpBuilt
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBuilt.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem values_direct : checked r#"var z=new RegExp('ace','is');assert.sameValue(z.dotAll,true);assert.sameValue(z.ignoreCase,true);assert.sameValue(z.global,false);"# = some true := by kernel_rfl

theorem values_none : checked r#"var z=new RegExp;assert.sameValue(z.lastIndex,0);assert.notSameValue(z.lastIndex,-0);"# = some true := by kernel_rfl

theorem values_omitted : checked r#"var z=new RegExp(undefined,void 0);assert.sameValue(z.multiline,false);"# = some true := by kernel_rfl

theorem values_immediate : checked r#"var z=new RegExp((function(){})());assert.sameValue(typeof z.source,'string');"# = some true := by kernel_rfl

theorem values_hoisted : checked r#"var z=RegExp(forward);assert.sameValue(z.global,false);var forward;"# = some true := by kernel_rfl

theorem values_missing : checked r#"var z=new RegExp({}.absent,{}.alsoAbsent);assert.sameValue(z.sticky,false);"# = some true := by kernel_rfl

theorem values_primitive : checked r#"var z=new RegExp(false,'m');assert.sameValue(z.multiline,true);"# = some true := by kernel_rfl

theorem values_compiled : checked r#"var rx=new RegExp('ok','mg');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBuilt.Controls

#print axioms JsProof.Test262.RegExpBuilt.Controls.values_direct
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_none
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_omitted
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_immediate
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_hoisted
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_missing
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_primitive
#print axioms JsProof.Test262.RegExpBuilt.Controls.values_compiled
