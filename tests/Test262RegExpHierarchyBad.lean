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

theorem bad_marker : checked r#"Function.prototype.probeX=0;assert.sameValue(RegExp.prototype.probeX,0);"# = some false := by kernel_rfl

theorem bad_value : checked r#"var r=new RegExp();RegExp.prototype.probeX=3;assert.sameValue(r.probeX,4);"# = some false := by kernel_rfl

theorem bad_ctor : checked r#"var ctor=RegExp.prototype.constructor;var value=new ctor();assert.sameValue(value instanceof RegExp,false);assert.sameValue(value.constructor,RegExp);"# = some false := by kernel_rfl

theorem bad_ordinary : checked r#"var result=Object.prototype.toString.call(RegExp.prototype);assert.sameValue(result,"[object RegExp]");"# = some false := by kernel_rfl

theorem bad_shadow : checked r#"var a=new RegExp;a.toString=Object.prototype.toString;assert.sameValue(a.toString(),"[object "+"Object"+"]");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpHierarchy.Controls

#print axioms JsProof.Test262.RegExpHierarchy.Controls.bad_marker
#print axioms JsProof.Test262.RegExpHierarchy.Controls.bad_value
#print axioms JsProof.Test262.RegExpHierarchy.Controls.bad_ctor
#print axioms JsProof.Test262.RegExpHierarchy.Controls.bad_ordinary
#print axioms JsProof.Test262.RegExpHierarchy.Controls.bad_shadow
