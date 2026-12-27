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

theorem alias_n1_ok : checked r#"var b=new ArrayBuffer(1);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem alias_n1_null : checked r#"var b=new ArrayBuffer(1);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem alias_n8_ok : checked r#"var b=new ArrayBuffer(8);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem alias_n8_null : checked r#"var b=new ArrayBuffer(8);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConversion.Controls

#print axioms JsProof.Test262.DataViewConversion.Controls.alias_n1_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.alias_n1_null
#print axioms JsProof.Test262.DataViewConversion.Controls.alias_n8_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.alias_n8_null
