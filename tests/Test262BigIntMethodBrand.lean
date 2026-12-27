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

theorem brand_box : checked r#"assert.sameValue(BigInt.prototype.valueOf.call(Object(-20n)),-20n);"# = some true := by kernel_rfl

theorem brand_default : checked r#"assert.sameValue(BigInt.prototype.toString.call(Object(12n)),"12");"# = some true := by kernel_rfl

theorem brand_computed : checked r#"assert.sameValue(BigInt("0b100101").valueOf(),37n);"# = some true := by kernel_rfl

theorem brand_rounded : checked r#"assert.sameValue(BigInt(9007199254740993).valueOf(),9007199254740992n);"# = some true := by kernel_rfl

theorem brand_alias : checked r#"var f=BigInt.prototype.valueOf;assert.sameValue(typeof f,"function");assert.sameValue(f.call(Object(1n)),1n);"# = some true := by kernel_rfl

theorem brand_name : checked r#"var toString=BigInt.prototype.toString;assert.sameValue(toString.call(10n,11),"a");"# = some true := by kernel_rfl

theorem brand_wrong_value : checked r#"var f=BigInt.prototype.valueOf;assert.sameValue(f.call(1n),2n);"# = some false := by kernel_rfl

theorem brand_wrong_precision : checked r#"assert.sameValue(BigInt(9007199254740993).valueOf(),9007199254740993n);"# = some false := by kernel_rfl

theorem brand_no_get : checked r#"var obj={valueOf:function(){throw new Test262Error("no")},[Symbol.toPrimitive]:function(){throw new Test262Error("no")}};assert.throws(TypeError,function(){BigInt.prototype.valueOf.call(obj);});"# = some true := by kernel_rfl

theorem brand_array : checked r#"assert.throws(TypeError,function(){BigInt.prototype.valueOf.call([0n]);});"# = some true := by kernel_rfl

theorem brand_fake : checked r#"assert.throws(TypeError,function(){BigInt.prototype.valueOf.call({value:1n});});"# = some true := by kernel_rfl

theorem brand_number : checked r#"assert.throws(TypeError,function(){BigInt.prototype.valueOf.call(Object(1));});"# = some true := by kernel_rfl

theorem brand_symbol : checked r#"assert.throws(TypeError,function(){BigInt.prototype.valueOf.call(Symbol());});"# = some true := by kernel_rfl

end JsProof.Test262.BigIntMethod.Controls

#print axioms JsProof.Test262.BigIntMethod.Controls.brand_box
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_default
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_computed
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_rounded
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_alias
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_name
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_wrong_value
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_wrong_precision
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_no_get
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_array
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_fake
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_number
#print axioms JsProof.Test262.BigIntMethod.Controls.brand_symbol
