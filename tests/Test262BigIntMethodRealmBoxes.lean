import Test262BigIntMethodRealm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntMethodRealm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem boxes_number : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(42));assert.sameValue(BigInt.prototype.valueOf.call(box),42n);"# = some true := by kernel_rfl

theorem boxes_round : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(9007199254740993));assert.sameValue(BigInt.prototype.valueOf.call(box),9007199254740992n);"# = some true := by kernel_rfl

theorem boxes_text_exact : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt("9007199254740993"));assert.sameValue(BigInt.prototype.valueOf.call(box),9007199254740993n);"# = some true := by kernel_rfl

theorem boxes_flag : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(true));assert.sameValue(BigInt.prototype.valueOf.call(box),1n);"# = some true := by kernel_rfl

theorem boxes_big : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(-42n));assert.sameValue(BigInt.prototype.valueOf.call(box),-42n);"# = some true := by kernel_rfl

theorem boxes_value_wrong : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(-42n));assert.sameValue(BigInt.prototype.valueOf.call(box),42n);"# = some false := by kernel_rfl

theorem boxes_precision_wrong : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(9007199254740993));assert.sameValue(BigInt.prototype.valueOf.call(box),9007199254740993n);"# = some false := by kernel_rfl

theorem boxes_string : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt("0b101010"));assert.sameValue(BigInt.prototype.toString.call(box),"42");"# = some true := by kernel_rfl

theorem boxes_x : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(-42n));assert.sameValue(BigInt.prototype.toString.call(box,16),"-2a");"# = some true := by kernel_rfl

theorem boxes_default : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.toString.call(box,undefined),"0");"# = some true := by kernel_rfl

theorem boxes_to_primitive : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(127n));assert.sameValue(BigInt.prototype.toString.call(box,{valueOf:function(){return 16;}}),"7f");"# = some true := by kernel_rfl

theorem boxes_wrong_alphabet : checked r#"var far=$262.createRealm().global;var box=far.Object(far.BigInt(35n));assert.sameValue(BigInt.prototype.toString.call(box,36),"Z");"# = some false := by kernel_rfl

end JsProof.Test262.BigIntMethodRealm.Controls

#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_number
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_round
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_text_exact
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_flag
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_big
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_value_wrong
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_precision_wrong
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_string
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_x
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_default
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_to_primitive
#print axioms JsProof.Test262.BigIntMethodRealm.Controls.boxes_wrong_alphabet
