import Test262BoxedMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoxedMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_proto : checked r#"assert.sameValue(Boolean.prototype.valueOf(true),false);"# = some true := by kernel_rfl

theorem direct_truth : checked r#"assert.sameValue((new Boolean(new Object())).toString(false),'true');"# = some true := by kernel_rfl

theorem direct_nan : checked r#"assert.sameValue(new Number(NaN).valueOf('arg'),NaN);"# = some true := by kernel_rfl

theorem direct_negative : checked r#"assert.sameValue((new Number(-0)).valueOf(),-0);"# = some true := by kernel_rfl

theorem direct_infinity : checked r#"assert.sameValue((new Number(Number.NEGATIVE_INFINITY)).valueOf(),-Infinity);"# = some true := by kernel_rfl

theorem direct_string : checked r#"assert.sameValue(new String('x').valueOf(1),'x');"# = some true := by kernel_rfl

theorem direct_zero : checked r#"assert.sameValue(new Boolean(-0).valueOf(),true);"# = some false := by kernel_rfl

theorem direct_signed : checked r#"assert.sameValue(new Number(-0).valueOf(),0);"# = some false := by kernel_rfl

theorem direct_truthy : checked r#"assert.sameValue(new Boolean(NaN).toString(),'true');"# = some false := by kernel_rfl

theorem direct_empty : checked r#"assert.sameValue(String.prototype.toString(42),'String');"# = some false := by kernel_rfl

end JsProof.Test262.BoxedMethod.Controls

#print axioms JsProof.Test262.BoxedMethod.Controls.direct_proto
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_truth
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_nan
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_negative
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_infinity
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_string
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_zero
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_signed
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_truthy
#print axioms JsProof.Test262.BoxedMethod.Controls.direct_empty
