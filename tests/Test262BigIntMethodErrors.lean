import Test262BigIntMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_prototype : checked r#"assert.throws(TypeError,function(){BigInt.prototype.toString(1);});"# = some true := by kernel_rfl

theorem errors_order : checked r#"assert.throws(RangeError,function(){BigInt.prototype.toString(1);});"# = some false := by kernel_rfl

theorem errors_receiver : checked r#"assert.throws(TypeError,function(){BigInt.prototype.valueOf();});"# = some true := by kernel_rfl

theorem errors_radix_symbol : checked r#"assert.throws(TypeError,function(){(0n).toString(Symbol());});"# = some true := by kernel_rfl

theorem errors_radix_bigint : checked r#"assert.throws(TypeError,function(){(0n).toString(10n);});"# = some true := by kernel_rfl

theorem errors_abrupt : checked r#"assert.throws(TypeError,function(){(0n).toString({valueOf:undefined,toString:undefined});});"# = some true := by kernel_rfl

theorem errors_undefined_result : checked r#"assert.throws(RangeError,function(){(0n).toString({valueOf:function(){return undefined;}});});"# = some true := by kernel_rfl

theorem errors_not_finite : checked r#"assert.throws(RangeError,function(){(1n).toString(Infinity);});"# = some true := by kernel_rfl

theorem errors_above : checked r#"assert.throws(TypeError,function(){(1n).toString(37);});"# = some false := by kernel_rfl

theorem errors_ignored : checked r#"assert.throws(RangeError,function(){(1n).toString(2);});"# = some false := by kernel_rfl

end JsProof.Test262.BigIntMethod.Controls

#print axioms JsProof.Test262.BigIntMethod.Controls.errors_prototype
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_order
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_receiver
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_radix_symbol
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_radix_bigint
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_abrupt
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_undefined_result
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_not_finite
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_above
#print axioms JsProof.Test262.BigIntMethod.Controls.errors_ignored
