import Test262SpeciesProbe
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesProbes.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem concat_global : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[]; records.constructor={}; records.constructor[Symbol.species]=parseInt; assert.throws(TypeError,function(){records.concat();});"# = some true := by kernel_rfl

theorem concat_alias : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.concat();});"# = some true := by kernel_rfl

theorem concat_member : checked r#"assert.sameValue(isConstructor(Number.parseInt),false); var records=[9]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.concat();});"# = some true := by kernel_rfl

theorem concat_reversed : checked r#"assert.sameValue(isConstructor(Number.parseInt),false); var records=[5,0,11]; records.constructor={}; records.constructor[Symbol.species]=parseInt; assert.throws(TypeError,function(){records.concat();});"# = some true := by kernel_rfl

theorem concat_decimal : checked r#"assert.sameValue(isConstructor(parseFloat),false); var records=[9,8,7]; records.constructor={}; records.constructor[Symbol.species]=Number.parseFloat; assert.throws(TypeError,function(){records.concat();});"# = some true := by kernel_rfl

theorem concat_comments : checked r#"assert.sameValue(isConstructor(Number.parseFloat),false,'check helper result');
var more=[1,4,3];
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(TypeError,function(){more.concat();},'allocation should fail');"# = some true := by kernel_rfl

theorem concat_wrong_probe : checked r#"assert.sameValue(isConstructor(parseInt),true); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.concat();});"# = some false := by kernel_rfl

theorem concat_wrong_member : checked r#"assert.sameValue(isConstructor(Number.parseFloat),true,'check helper result');
var more=[1,4,3];
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(TypeError,function(){more.concat();},'allocation should fail');"# = some false := by kernel_rfl

theorem concat_wrong_range : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(RangeError,function(){records.concat();});"# = some false := by kernel_rfl

theorem concat_wrong_harness : checked r#"assert.sameValue(isConstructor(Number.parseFloat),false,'check helper result');
var more=[1,4,3];
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(Test262Error,function(){more.concat();},'allocation should fail');"# = some false := by kernel_rfl

theorem concat_wrong_both : checked r#"assert.sameValue(isConstructor(parseInt),true); var records=[]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(RangeError,function(){records.concat();});"# = some false := by kernel_rfl

theorem concat_wrong_decimal : checked r#"assert.sameValue(isConstructor(parseFloat),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseFloat; assert.throws(RangeError,function(){records.concat();});"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesProbes.Controls

#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_global
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_alias
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_member
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_reversed
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_decimal
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_comments
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_wrong_probe
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_wrong_member
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_wrong_range
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_wrong_harness
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_wrong_both
#print axioms JsProof.Test262.SpeciesProbes.Controls.concat_wrong_decimal
