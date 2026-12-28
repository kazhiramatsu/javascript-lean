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

theorem lower_plain : checked r#"var pass=true;for(var unit=99;unit<=103;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some true := by kernel_rfl

theorem lower_single : checked r#"var pass=true;for(var unit=122;unit<=122;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some true := by kernel_rfl

theorem lower_stride : checked r#"var pass=true;for(var unit=113;unit<=115;unit++){var v=String.fromCharCode(unit%48);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpControl.Controls

#print axioms JsProof.Test262.RegExpControl.Controls.lower_plain
#print axioms JsProof.Test262.RegExpControl.Controls.lower_single
#print axioms JsProof.Test262.RegExpControl.Controls.lower_stride
