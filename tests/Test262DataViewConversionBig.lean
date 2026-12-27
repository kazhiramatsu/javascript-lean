import Test262DataViewConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem big_exact : checked r#"var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem big_wrong_missing : checked r#"var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});"# = some false := by kernel_rfl

theorem big_wrong_fraction : checked r#"var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});"# = some false := by kernel_rfl

theorem big_wrong_result : checked r#"var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,null);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConversion.Controls

#print axioms JsProof.Test262.DataViewConversion.Controls.big_exact
#print axioms JsProof.Test262.DataViewConversion.Controls.big_wrong_missing
#print axioms JsProof.Test262.DataViewConversion.Controls.big_wrong_fraction
#print axioms JsProof.Test262.DataViewConversion.Controls.big_wrong_result
