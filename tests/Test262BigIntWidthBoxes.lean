import Test262BigIntWidth
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntWidth.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem boxes_bool : checked r#"assert.sameValue(BigInt.asIntN(Object(true),Object(true)),-1n);"# = some true := by kernel_rfl

theorem boxes_symbol : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(Object(Symbol()),0n);});assert.throws(TypeError,function(){BigInt.asIntN(1,Object(Symbol('a')));});"# = some true := by kernel_rfl

theorem boxes_null : checked r#"assert.sameValue(BigInt.asIntN(Object(null),1n),0n);assert.throws(SyntaxError,function(){BigInt.asIntN(1,Object(undefined));});"# = some true := by kernel_rfl

theorem boxes_array : checked r#"assert.sameValue(BigInt.asUintN([3],[10n]),2n);assert.sameValue(BigInt.asIntN([],[]),0n);"# = some true := by kernel_rfl

theorem boxes_large : checked r#"assert.sameValue(BigInt.asUintN(64,[9007199254740993n]),9007199254740993n);"# = some true := by kernel_rfl

theorem boxes_number : checked r#"assert.sameValue(BigInt.asIntN(['4'],[15]),-1n);"# = some true := by kernel_rfl

theorem boxes_wrong : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(3,[1n]);});"# = some false := by kernel_rfl

theorem boxes_strings : checked r#"assert.throws(RangeError,function(){BigInt.asIntN(['-1'],[]);});"# = some true := by kernel_rfl

end JsProof.Test262.BigIntWidth.Controls

#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_bool
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_symbol
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_null
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_array
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_large
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_number
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_wrong
#print axioms JsProof.Test262.BigIntWidth.Controls.boxes_strings
