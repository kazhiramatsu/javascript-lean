import Test262TypedArrayConcrete
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConcrete.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem constructor_signed : checked r#"assert.sameValue(isConstructor(Int8Array),true);new Int8Array();"# = some true := by kernel_rfl

theorem constructor_type_signed : checked r#"assert.sameValue(typeof Int8Array,'function');"# = some true := by kernel_rfl

theorem constructor_signed_fail : checked r#"assert.sameValue(isConstructor(Int8Array),false);new Int8Array();"# = some false := by kernel_rfl

theorem constructor_type_signed_fail : checked r#"assert.sameValue(typeof Int8Array,'object');"# = some false := by kernel_rfl

theorem constructor_double : checked r#"assert.sameValue(isConstructor(Float64Array),true);new Float64Array();"# = some true := by kernel_rfl

theorem constructor_type_double : checked r#"assert.sameValue(typeof Float64Array,'function');"# = some true := by kernel_rfl

theorem constructor_double_fail : checked r#"assert.sameValue(isConstructor(Float64Array),false);new Float64Array();"# = some false := by kernel_rfl

theorem constructor_type_double_fail : checked r#"assert.sameValue(typeof Float64Array,'object');"# = some false := by kernel_rfl

theorem constructor_big : checked r#"assert.sameValue(isConstructor(BigInt64Array),true);new BigInt64Array(0);"# = some true := by kernel_rfl

theorem constructor_type_big : checked r#"assert.sameValue(typeof BigInt64Array,'function');"# = some true := by kernel_rfl

theorem constructor_big_fail : checked r#"assert.sameValue(isConstructor(BigInt64Array),false);new BigInt64Array(0);"# = some false := by kernel_rfl

theorem constructor_type_big_fail : checked r#"assert.sameValue(typeof BigInt64Array,'object');"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayConcrete.Controls

#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_signed
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_type_signed
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_signed_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_type_signed_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_double
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_type_double
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_double_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_type_double_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_big
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_type_big
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_big_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.constructor_type_big_fail
