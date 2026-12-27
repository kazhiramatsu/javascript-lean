import Test262DataViewBytes
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewBytes.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem alias_big : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(1,0x1234);assert.sameValue(u[4],0x12);"# = some true := by kernel_rfl

theorem alias_big_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(1,0x1234);assert.sameValue(u[4],0x34);"# = some false := by kernel_rfl

theorem alias_little : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(1,0x89abcdef,true);assert.sameValue(u[4],0xef);"# = some true := by kernel_rfl

theorem alias_little_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(1,0x89abcdef,true);assert.sameValue(u[4],0x89);"# = some false := by kernel_rfl

theorem alias_endian : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(1,0x1234,true);assert.sameValue(e.getUint16(4),0x3412);"# = some true := by kernel_rfl

theorem alias_endian_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(1,0x1234,true);assert.sameValue(e.getUint16(4),0x1234);"# = some false := by kernel_rfl

theorem alias_overlap : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(1,0x89abcdef,true);e.setUint16(5,0x1234);assert.sameValue(d.getUint32(1,true),0x893412ef);"# = some true := by kernel_rfl

theorem alias_overlap_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(1,0x89abcdef,true);e.setUint16(5,0x1234);assert.sameValue(d.getUint32(1,true),0x891234ef);"# = some false := by kernel_rfl

theorem alias_before : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);e.setUint32(1,0x89abcdef);d.setUint16(0,0x1234);assert.sameValue(e.getUint16(1),0x89ab);"# = some true := by kernel_rfl

theorem alias_before_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);e.setUint32(1,0x89abcdef);d.setUint16(0,0x1234);assert.sameValue(e.getUint16(1),0xcdef);"# = some false := by kernel_rfl

theorem alias_after : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);e.setUint32(13,0x89abcdef);d.setBigInt64(2,-1n);assert.sameValue(e.getUint32(13),0x89abcdef);"# = some true := by kernel_rfl

theorem alias_after_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);e.setUint32(13,0x89abcdef);d.setBigInt64(2,-1n);assert.sameValue(e.getUint32(13),0xffffffff);"# = some false := by kernel_rfl

theorem alias_distinct : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt16(0,-1);var f=new DataView(new ArrayBuffer(16));f.setInt16(0,23);assert.sameValue(e.getInt16(3),-1);"# = some true := by kernel_rfl

theorem alias_distinct_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt16(0,-1);var f=new DataView(new ArrayBuffer(16));f.setInt16(0,23);assert.sameValue(e.getInt16(3),23);"# = some false := by kernel_rfl

theorem alias_failure : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(12,0x12345678);assert.throws(RangeError,function(){d.setUint32(13,0xffffffff);});assert.sameValue(e.getUint32(15),0x12345678);"# = some true := by kernel_rfl

theorem alias_failure_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(12,0x12345678);assert.throws(RangeError,function(){d.setUint32(13,0xffffffff);});assert.sameValue(e.getUint32(15),0xffffffff);"# = some false := by kernel_rfl

theorem alias_no_partial : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(0,0x12345678);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setUint32(0,v);});assert.sameValue(u[4],0x34);"# = some true := by kernel_rfl

theorem alias_no_partial_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(0,0x12345678);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setUint32(0,v);});assert.sameValue(u[4],0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBytes.Controls

#print axioms JsProof.Test262.DataViewBytes.Controls.alias_big
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_big_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_little
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_little_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_endian
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_endian_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_overlap
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_overlap_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_before
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_before_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_after
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_after_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_distinct
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_distinct_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_failure
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_failure_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_no_partial
#print axioms JsProof.Test262.DataViewBytes.Controls.alias_no_partial_wrong
