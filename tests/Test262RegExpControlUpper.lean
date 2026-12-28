import Test262RegExpControl
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpControl.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem upper_first : checked r#"var pass=true;for(var unit=0x41;unit<=0X43;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some true := by kernel_rfl

theorem upper_last : checked r#"var pass=true;for(var unit=88;unit<=90;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some true := by kernel_rfl

theorem upper_shift : checked r#"var pass=true;for(var unit=72;unit<=75;unit++){var v=String.fromCharCode(unit%64);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpControl.Controls

#print axioms JsProof.Test262.RegExpControl.Controls.upper_first
#print axioms JsProof.Test262.RegExpControl.Controls.upper_last
#print axioms JsProof.Test262.RegExpControl.Controls.upper_shift
