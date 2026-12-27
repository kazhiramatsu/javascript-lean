import Test262DataViewDetach
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewDetach.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem convert_index : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.getInt32(v);});"# = some true := by kernel_rfl

theorem convert_index_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){d.getInt32(v);});"# = some false := by kernel_rfl

theorem convert_value : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setUint16(0,v);});"# = some true := by kernel_rfl

theorem convert_value_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={toString(){throw new Test262Error();}};assert.throws(TypeError,function(){d.setUint16(0,v);});"# = some false := by kernel_rfl

theorem convert_bigint : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setBigInt64(0,v);});"# = some true := by kernel_rfl

theorem convert_bigint_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){d.setBigInt64(0,v);});"# = some false := by kernel_rfl

theorem convert_first : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={valueOf(){throw new Test262Error();}};assert.throws(RangeError,function(){d.setInt32(-1,v);});"# = some true := by kernel_rfl

theorem convert_first_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setInt32(-1,v);});"# = some false := by kernel_rfl

theorem convert_symbol : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v=Symbol();assert.throws(TypeError,function(){d.setInt32(0,v);});"# = some true := by kernel_rfl

theorem convert_symbol_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);var v=Symbol();assert.throws(RangeError,function(){d.setInt32(0,v);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDetach.Controls

#print axioms JsProof.Test262.DataViewDetach.Controls.convert_index
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_index_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_value
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_value_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_bigint
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_bigint_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_first
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_first_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_symbol
#print axioms JsProof.Test262.DataViewDetach.Controls.convert_symbol_wrong
