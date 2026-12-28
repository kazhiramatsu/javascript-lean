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

theorem bad_late : checked r#"var pass=true;for(var unit=78;unit<=80;unit++){var v=String.fromCharCode(unit%16);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some false := by kernel_rfl

theorem bad_first : checked r#"var pass=true;for(var unit=65;unit<=67;unit++){var v=String.fromCharCode(unit%31);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some false := by kernel_rfl

theorem bad_zero : checked r#"var pass=true;for(var unit=112;unit<=112;unit++){var v=String.fromCharCode(unit%16);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some false := by kernel_rfl

theorem bad_large : checked r#"var pass=true;for(var unit=99;unit<=99;unit++){var v=String.fromCharCode(unit%65536);var m=(new RegExp("\\c"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,"result");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpControl.Controls

#print axioms JsProof.Test262.RegExpControl.Controls.bad_late
#print axioms JsProof.Test262.RegExpControl.Controls.bad_first
#print axioms JsProof.Test262.RegExpControl.Controls.bad_zero
#print axioms JsProof.Test262.RegExpControl.Controls.bad_large
