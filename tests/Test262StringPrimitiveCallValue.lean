import Test262StringPrimitiveCall
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPrimitiveCall.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_nan : checked r#"if('lemon'.charAt(Number.NaN)!=='l'){throw new Test262Error('unit '+('lemon'.charAt(Number.NaN)));}if('lemon'.charAt('wrong')!=='l'){throw new Test262Error('unit '+('lemon'.charAt('wrong')));}"# = some true := by kernel_rfl

theorem value_zeros : checked r#"if('lemon'.charAt(-0.0)!=='l'){throw new Test262Error('unit '+('lemon'.charAt(-0.0)));}if('lemon'.charAt(0.0)!=='l'){throw new Test262Error('unit '+('lemon'.charAt(0.0)));}"# = some true := by kernel_rfl

theorem value_own : checked r#"assert.sameValue('two,three'.indexOf(['two','three']),0);"# = some true := by kernel_rfl

theorem value_single : checked r#"assert.sameValue('xyz2'.indexOf([2]),3);"# = some true := by kernel_rfl

theorem value_empty : checked r#"assert.sameValue('abcd'.indexOf([]),0);"# = some true := by kernel_rfl

theorem value_object : checked r#"assert.sameValue('X[object Object]'.indexOf({}),1);"# = some true := by kernel_rfl

theorem value_decimal_round : checked r#"assert.sameValue('z12.375z'.indexOf(12.375),1);"# = some true := by kernel_rfl

theorem value_nonfinite : checked r#"assert.sameValue('[NaN]'.indexOf(Number.NaN),1);"# = some true := by kernel_rfl

theorem value_equal : checked r#"assert.sameValue('foo'.charCodeAt(3),NaN);"# = some true := by kernel_rfl

end JsProof.Test262.StringPrimitiveCall.Controls

#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_nan
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_zeros
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_own
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_single
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_empty
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_object
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_decimal_round
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_nonfinite
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.value_equal
