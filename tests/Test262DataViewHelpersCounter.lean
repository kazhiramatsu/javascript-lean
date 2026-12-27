import Test262DataViewHelpers
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewHelpers.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem counter_once : checked r#"var seen = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);"# = some true := by kernel_rfl

theorem counter_once_wrong : checked r#"var seen = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 0);"# = some false := by kernel_rfl

theorem counter_too_large : checked r#"var seen = 3; var index = { valueOf: function() { seen += 4; return 33; } }; var buf = new ArrayBuffer(3); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 7);"# = some true := by kernel_rfl

theorem counter_too_large_wrong : checked r#"var seen = 3; var index = { valueOf: function() { seen += 4; return 33; } }; var buf = new ArrayBuffer(3); $DETACHBUFFER(buf); assert.throws(RangeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 7);"# = some false := by kernel_rfl

theorem counter_repeat : checked r#"var seen = 8; var index = { valueOf: function() { seen += 3; return 0; } }; var buf = new ArrayBuffer(1); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 11);"# = some true := by kernel_rfl

theorem counter_repeat_wrong : checked r#"var seen = 8; var index = { valueOf: function() { seen += 3; return 0; } }; var buf = new ArrayBuffer(1); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 14);"# = some false := by kernel_rfl

theorem counter_twice : checked r#"var seen = 8; var index = { valueOf: function() { seen += 2; return 2; } }; var buf = new ArrayBuffer(1); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 10);"# = some true := by kernel_rfl

theorem counter_twice_wrong : checked r#"var seen = 8; var index = { valueOf: function() { seen += 2; return 2; } }; var buf = new ArrayBuffer(1); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 12);"# = some false := by kernel_rfl

theorem counter_exact : checked r#"var seen = 4096; var index = { valueOf: function() { seen += 4096; return 4096; } }; var buf = new ArrayBuffer(4096); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 8192);"# = some true := by kernel_rfl

theorem counter_exact_wrong : checked r#"var seen = 4096; var index = { valueOf: function() { seen += 4096; return 4096; } }; var buf = new ArrayBuffer(4096); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 8191);"# = some false := by kernel_rfl

theorem counter_abrupt : checked r#"var seen = 4; var index = { valueOf: function() { seen += 0; return 7; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 4);"# = some true := by kernel_rfl

theorem counter_abrupt_wrong : checked r#"var seen = 4; var index = { valueOf: function() { seen += 0; return 7; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(Test262Error,function(){ new DataView(buf,index); }); assert.sameValue(seen, 4);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewHelpers.Controls

#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_once
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_once_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_too_large
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_too_large_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_repeat
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_repeat_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_twice
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_twice_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_exact
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_exact_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_abrupt
#print axioms JsProof.Test262.DataViewHelpers.Controls.counter_abrupt_wrong
