import Test262DataViewConstruct
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewConstruct.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effect_detach : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some true := by kernel_rfl

theorem effect_offset_overflow : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 5; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(RangeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some true := by kernel_rfl

theorem effect_at_end : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 4; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some true := by kernel_rfl

theorem effect_before_raise : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { throw new Test262Error(); }}); assert.throws(Test262Error,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some true := by kernel_rfl

theorem effect_conversion_lost : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,false);"# = some false := by kernel_rfl

theorem effect_wrong_brand : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(RangeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some false := by kernel_rfl

theorem effect_early_order : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 5; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some false := by kernel_rfl

theorem effect_detach_error : checked r#"var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,"prototype",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(Test262Error,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConstruct.Controls

#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_detach
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_offset_overflow
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_at_end
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_before_raise
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_conversion_lost
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_wrong_brand
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_early_order
#print axioms JsProof.Test262.DataViewConstruct.Controls.effect_detach_error
