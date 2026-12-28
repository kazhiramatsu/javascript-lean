import Test262RegExpControl
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpControl.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var String=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){String=false;}}assert.sameValue(String,true,\"result\");" = false := by kernel_rfl

theorem excluded_alias : accepted "var unit=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){unit=false;}}assert.sameValue(unit,true,\"result\");" = false := by kernel_rfl

theorem excluded_rebind : accepted "var RegExp=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){RegExp=false;}}assert.sameValue(RegExp,true,\"result\");" = false := by kernel_rfl

theorem excluded_stray : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((x===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_different : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==unit)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_stale : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){v=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_missing : accepted "var pass=true;for(var unit=67;unit<=70;unit\n++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_strict_guard : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m==null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_false_result : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,false,\"result\");" = false := by kernel_rfl

theorem excluded_tail : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");throw 1;" = false := by kernel_rfl

theorem excluded_zero : accepted "var pass=true;for(var unit=65;unit<=70;unit++){var v=String.fromCharCode(unit%0);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_not_letters : accepted "var pass=true;for(var unit=63;unit<=67;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_reverse : accepted "var pass=true;for(var unit=70;unit<=66;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_wrong_pattern : accepted "var pass=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\C\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){pass=false;}}assert.sameValue(pass,true,\"result\");" = false := by kernel_rfl

theorem excluded_reserved : accepted "var assert=true;for(var unit=67;unit<=70;unit++){var v=String.fromCharCode(unit%32);var m=(new RegExp(\"\\\\c\"+String.fromCharCode(unit))).exec(v);if((m===null)||(m[0]!==v)){assert=false;}}assert.sameValue(assert,true,\"result\");" = false := by kernel_rfl

end JsProof.Test262.RegExpControl.Boundary

#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_stray
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_stale
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_strict_guard
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_false_result
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_zero
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_not_letters
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_reverse
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_wrong_pattern
#print axioms JsProof.Test262.RegExpControl.Boundary.excluded_reserved
