import Test262StringSplitProbe
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSplitProbe.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem argument_invoke : checked r#"var y=function(){return "idnull20";}().split(null); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"id"); assert.sameValue(y[1],"20");"# = some true := by kernel_rfl

theorem argument_coerce : checked r#"var src={toString:function(){}};var y=String(src).split(void 0); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"undefined");"# = some true := by kernel_rfl

theorem argument_fallback : checked r#"var src={valueOf:function(){return "violet";},toString:void 0};var y=new String(src).split(function(){}()); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"violet");"# = some true := by kernel_rfl

theorem argument_neq : checked r#"var x=new Boolean; x.split=String.prototype.split; var y=x.split("c"!=="\u0063",function(){return 1;}(),null); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some true := by kernel_rfl

theorem argument_false : checked r#"var x=new Boolean; x.split=String.prototype.split; var y=x.split("c"!=="\u0063",function(){return 0;}(),null); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some false := by kernel_rfl

theorem argument_truncate : checked r#"var y=function(){return "idnull20";}().split(null,1); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],"id"); assert.sameValue(y[1],"20");"# = some false := by kernel_rfl

theorem argument_undefined : checked r#"var src={toString:function(){}};var y=String(src).split(void 0); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],"");"# = some false := by kernel_rfl

end JsProof.Test262.StringSplitProbe.Controls

#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_invoke
#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_coerce
#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_fallback
#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_neq
#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_false
#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_truncate
#print axioms JsProof.Test262.StringSplitProbe.Controls.argument_undefined
