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

theorem bad_sign : checked r#"var z=new RegExp('hi');assert.sameValue(z.lastIndex,-0);"# = some false := by kernel_rfl

theorem bad_type : checked r#"var z=new RegExp('hi','y');assert.sameValue(typeof z.source,'object');"# = some false := by kernel_rfl

theorem bad_flag : checked r#"var z=new RegExp(new Object('x'),new Object('ms'));assert.sameValue(z.sticky,true);"# = some false := by kernel_rfl

theorem bad_same : checked r#"var z=new RegExp({toString(){return '.';}},'i');assert.notSameValue(z.ignoreCase,true);"# = some false := by kernel_rfl

theorem bad_empty : checked r#"var z=new RegExp(undefined,undefined);assert.sameValue(z.global,true);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpBuilt.Controls

#print axioms JsProof.Test262.RegExpBuilt.Controls.bad_sign
#print axioms JsProof.Test262.RegExpBuilt.Controls.bad_type
#print axioms JsProof.Test262.RegExpBuilt.Controls.bad_flag
#print axioms JsProof.Test262.RegExpBuilt.Controls.bad_same
#print axioms JsProof.Test262.RegExpBuilt.Controls.bad_empty
