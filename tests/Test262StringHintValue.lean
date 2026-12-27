import Test262StringHint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringHint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_first : checked r#"var p={valueOf:function(){throw 'skipped'},toString:function(){return 7}};if(String(p)!=='7'){throw new Test262Error('first '+(String(p)));}"# = some true := by kernel_rfl

theorem value_repeat : checked r#"var p={toString:function(){return {}} ,valueOf:function(){return false}};if(String(p)!=='false'){throw new Test262Error('fallback');}var p={toNumber:function(){return 9;}};if(String(p)!=='[object Object]'){throw new Test262Error('ignored');}"# = some true := by kernel_rfl

theorem value_boxes : checked r#"if(String(new Number(void 0))!=='NaN'){throw new Test262Error('nan');}
if(String(new Boolean(0))!=='false'){throw new Test262Error('false '+(Number(new Boolean(0))));}"# = some true := by kernel_rfl

theorem value_array : checked r#"if(String(new Array(3,2))!=='3,2'){throw new Test262Error('array');}"# = some true := by kernel_rfl

theorem value_bad_order : checked r#"var p={valueOf:function(){return 9},toString:function(){return 6}};if(String(p)!=='9'){throw new Test262Error('order');}"# = some false := by kernel_rfl

theorem value_wrong : checked r#"if(String(new Number(null))!=='NaN'){throw new Test262Error('null');}"# = some false := by kernel_rfl

end JsProof.Test262.StringHint.Controls

#print axioms JsProof.Test262.StringHint.Controls.value_first
#print axioms JsProof.Test262.StringHint.Controls.value_repeat
#print axioms JsProof.Test262.StringHint.Controls.value_boxes
#print axioms JsProof.Test262.StringHint.Controls.value_array
#print axioms JsProof.Test262.StringHint.Controls.value_bad_order
#print axioms JsProof.Test262.StringHint.Controls.value_wrong
