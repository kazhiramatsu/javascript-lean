import Test262TypedArrayBrand
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayBrands.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem tag_null : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(null),undefined);"# = some true := by kernel_rfl

theorem tag_wrong_null : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(null),'Int8Array');"# = some false := by kernel_rfl

theorem tag_symbol : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(Symbol('x')),undefined);"# = some true := by kernel_rfl

theorem tag_wrong_symbol : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(Symbol('x')),'Int8Array');"# = some false := by kernel_rfl

theorem tag_view : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(new DataView(new ArrayBuffer(2),1,1)),undefined);"# = some true := by kernel_rfl

theorem tag_wrong_view : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(new DataView(new ArrayBuffer(2),1,1)),'Int8Array');"# = some false := by kernel_rfl

theorem tag_buf : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(new ArrayBuffer(0)),undefined);"# = some true := by kernel_rfl

theorem tag_wrong_buf : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.call(new ArrayBuffer(0)),'Int8Array');"# = some false := by kernel_rfl

theorem tag_int8 : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;var v=new Int8Array(4);assert.sameValue(g.call(v),'Int8Array');"# = some true := by kernel_rfl

theorem tag_int8_wrong : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;var v=new Int8Array(4);assert.sameValue(g.call(v),'Uint8Array');"# = some false := by kernel_rfl

theorem tag_unbound_does_not_throw : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.throws(TypeError,function(){g();});"# = some false := by kernel_rfl

theorem tag_descriptor : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag).get;assert.sameValue(g.name,'get [Symbol.toStringTag]');"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Controls

#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_null
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_wrong_null
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_symbol
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_wrong_symbol
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_view
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_wrong_view
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_buf
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_wrong_buf
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_int8
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_int8_wrong
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_unbound_does_not_throw
#print axioms JsProof.Test262.TypedArrayBrands.Controls.tag_descriptor
