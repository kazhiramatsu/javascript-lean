import Test262DataViewBytes
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewBytes.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_suffix : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem bad_bigint : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,0xn);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem trailing_name : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigInt64(0,0x1nname);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem separated_suffix : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,0x01 n);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem legacy_oct : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(0,01);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem exponent : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat64(0,1.2e+);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem exponent_suffix : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat64(0,1.2e-4x);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem split_sign : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat64(0,1.2e +4);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem decimal_budget : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt8(0,101234567890123456789);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem keyword : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);let null=0;assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem symbol_shadow : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var Symbol=d;assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem object_shadow : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var Object=d;assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem array_shadow : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var Uint8Array=d;assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem assert_shadow : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var assert=d;assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem host : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);$DETACHBUFFER(b);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem handler : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8({valueOf(){return 1;},toString(){return 2;}},1);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem handler_line : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8({valueOf(){return\n1;}},1);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem handler_cr : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8({valueOf(){return\r1;}},1);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem handler_block : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8({valueOf(){return/*\n*/1;}},1);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem unknown_setter : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigInt16(0,1n);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem unsupported_store : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);u[0]=1;assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem extra_arg : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(0,1,1,true);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem missing_arg : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(,1);assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem unsafe_suffix : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(0,1);eval('1');assert.sameValue(d.getInt8(0),1);" = false := by kernel_rfl

theorem no_assertion : accepted "var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(0,1);" = false := by kernel_rfl

end JsProof.Test262.DataViewBytes.Boundary

#print axioms JsProof.Test262.DataViewBytes.Boundary.no_suffix
#print axioms JsProof.Test262.DataViewBytes.Boundary.bad_bigint
#print axioms JsProof.Test262.DataViewBytes.Boundary.trailing_name
#print axioms JsProof.Test262.DataViewBytes.Boundary.separated_suffix
#print axioms JsProof.Test262.DataViewBytes.Boundary.legacy_oct
#print axioms JsProof.Test262.DataViewBytes.Boundary.exponent
#print axioms JsProof.Test262.DataViewBytes.Boundary.exponent_suffix
#print axioms JsProof.Test262.DataViewBytes.Boundary.split_sign
#print axioms JsProof.Test262.DataViewBytes.Boundary.decimal_budget
#print axioms JsProof.Test262.DataViewBytes.Boundary.keyword
#print axioms JsProof.Test262.DataViewBytes.Boundary.symbol_shadow
#print axioms JsProof.Test262.DataViewBytes.Boundary.object_shadow
#print axioms JsProof.Test262.DataViewBytes.Boundary.array_shadow
#print axioms JsProof.Test262.DataViewBytes.Boundary.assert_shadow
#print axioms JsProof.Test262.DataViewBytes.Boundary.host
#print axioms JsProof.Test262.DataViewBytes.Boundary.handler
#print axioms JsProof.Test262.DataViewBytes.Boundary.handler_line
#print axioms JsProof.Test262.DataViewBytes.Boundary.handler_cr
#print axioms JsProof.Test262.DataViewBytes.Boundary.handler_block
#print axioms JsProof.Test262.DataViewBytes.Boundary.unknown_setter
#print axioms JsProof.Test262.DataViewBytes.Boundary.unsupported_store
#print axioms JsProof.Test262.DataViewBytes.Boundary.extra_arg
#print axioms JsProof.Test262.DataViewBytes.Boundary.missing_arg
#print axioms JsProof.Test262.DataViewBytes.Boundary.unsafe_suffix
#print axioms JsProof.Test262.DataViewBytes.Boundary.no_assertion
