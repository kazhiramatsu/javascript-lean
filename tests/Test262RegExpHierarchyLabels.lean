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

theorem tag_shadow : checked r#"var a=new RegExp;a.toString=Object.prototype.toString;assert.sameValue(a.toString(),"[object "+"RegExp"+"]");"# = some true := by kernel_rfl

theorem tag_ordinary : checked r#"var result=Object.prototype.toString.call(RegExp.prototype);assert.sameValue(result,"[object Object]");"# = some true := by kernel_rfl

theorem tag_exec : checked r#"assert.throws(TypeError,function(){RegExp.prototype.exec('ab');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpHierarchy.Controls

#print axioms JsProof.Test262.RegExpHierarchy.Controls.tag_shadow
#print axioms JsProof.Test262.RegExpHierarchy.Controls.tag_ordinary
#print axioms JsProof.Test262.RegExpHierarchy.Controls.tag_exec
