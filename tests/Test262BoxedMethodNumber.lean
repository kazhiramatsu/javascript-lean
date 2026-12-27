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

theorem loan_beforeRange : checked r#"var t=new String('a');t.toString=Number.prototype.toString;assert.throws(TypeError,()=>{t.toString(0);});"# = some true := by kernel_rfl

theorem loan_wrongRange : checked r#"var t=new Boolean();t.toString=Number.prototype.toString;assert.throws(RangeError,()=>{t.toString(1);});"# = some false := by kernel_rfl

theorem loan_custom : checked r#"var t={x:1};t.toString=Number.prototype.toString;assert.throws(TypeError,()=>{t.toString(37);});"# = some true := by kernel_rfl

theorem loan_date : checked r#"var t=new Date(0);Object.defineProperty(t,'toString',{value:Number.prototype.toString});assert.throws(TypeError,()=>{t.toString(2);});"# = some true := by kernel_rfl

theorem loan_valid : checked r#"var t=new Number(3);Object.defineProperty(t,'toString',{value:Number.prototype.toString});assert.throws(TypeError,()=>{t.toString(2);});"# = some false := by kernel_rfl

theorem loan_validRange : checked r#"var t=new Number(5);t.toString=Number.prototype.toString;assert.throws(TypeError,()=>{t.toString(0);});"# = some false := by kernel_rfl

theorem loan_ordinary : checked r#"var t=new Object();t.toString=Number.prototype.toString;assert.throws(TypeError,()=>{t.toString();});"# = some true := by kernel_rfl

theorem loan_inherited : checked r#"var t=new Boolean();t.toString=Number.prototype.toString;assert.throws(ReferenceError,()=>{t.toString(2);});"# = some false := by kernel_rfl

end JsProof.Test262.BoxedMethod.Controls

#print axioms JsProof.Test262.BoxedMethod.Controls.loan_beforeRange
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_wrongRange
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_custom
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_date
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_valid
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_validRange
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_ordinary
#print axioms JsProof.Test262.BoxedMethod.Controls.loan_inherited
