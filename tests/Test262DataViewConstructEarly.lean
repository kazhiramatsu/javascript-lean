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

theorem early_offset : checked r#"let make = Object.defineProperty(function(){}.bind(), "prototype", { get() { throw new Test262Error("not reached"); } }); let block = new ArrayBuffer(3); let off = 4; assert.throws(RangeError, () => { Reflect.construct(DataView, [block, off], make); });"# = some true := by kernel_rfl

theorem early_slot : checked r#"var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,3],make); });"# = some true := by kernel_rfl

theorem early_explicit : checked r#"var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{ get() { throw new Test262Error(); } }); assert.throws(RangeError, function() { Reflect.construct(DataView,[block,1,4],make); });"# = some true := by kernel_rfl

theorem early_equal : checked r#"let make = Object.defineProperty(function(){}.bind(), "prototype", { get() { throw new Test262Error("not reached"); } }); let block = new ArrayBuffer(3); let off = 3; assert.throws(Test262Error, () => { Reflect.construct(DataView, [block, off], make); });"# = some true := by kernel_rfl

theorem early_ignores_getter : checked r#"let make = Object.defineProperty(function(){}.bind(), "prototype", { get() { throw new Test262Error("not reached"); } }); let block = new ArrayBuffer(3); let off = 4; assert.throws(Test262Error, () => { Reflect.construct(DataView, [block, off], make); });"# = some false := by kernel_rfl

theorem early_complete_length : checked r#"var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,4],make); });"# = some false := by kernel_rfl

theorem early_just_fits : checked r#"var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{ get() { throw new Test262Error(); } }); assert.throws(RangeError, function() { Reflect.construct(DataView,[block,1,3],make); });"# = some false := by kernel_rfl

theorem early_wrong_type : checked r#"var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{ get() { throw new Test262Error(); } }); assert.throws(TypeError, function() { Reflect.construct(DataView,[block,1,3],make); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConstruct.Controls

#print axioms JsProof.Test262.DataViewConstruct.Controls.early_offset
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_slot
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_explicit
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_equal
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_ignores_getter
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_complete_length
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_just_fits
#print axioms JsProof.Test262.DataViewConstruct.Controls.early_wrong_type
