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

theorem filter_global : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[]; var hits=0; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem filter_alias : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,3);"# = some true := by kernel_rfl

theorem filter_member : checked r#"assert.sameValue(isConstructor(Number.parseInt),false); var records=[9]; var hits=3; var record=function(){hits+=0;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,3);"# = some true := by kernel_rfl

theorem filter_reversed : checked r#"assert.sameValue(isConstructor(Number.parseInt),false); var records=[5,0,11]; var hits=9; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,9)"# = some true := by kernel_rfl

theorem filter_decimal : checked r#"assert.sameValue(isConstructor(parseFloat),false); var records=[9,8,7]; var hits=0; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseFloat; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem filter_comments : checked r#"assert.sameValue(isConstructor(Number.parseFloat),false,'check helper result');
var more=[1,4,3];
var count=11;
var fn=function(){count+=1;};
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(TypeError,function(){more.filter(fn);},'allocation should fail');
assert.sameValue(count,11,'check that the callback was skipped');"# = some true := by kernel_rfl

theorem filter_wrong_probe : checked r#"assert.sameValue(isConstructor(parseInt),true); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,3);"# = some false := by kernel_rfl

theorem filter_wrong_member : checked r#"assert.sameValue(isConstructor(Number.parseFloat),true,'check helper result');
var more=[1,4,3];
var count=11;
var fn=function(){count+=1;};
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(TypeError,function(){more.filter(fn);},'allocation should fail');
assert.sameValue(count,11,'check that the callback was skipped');"# = some false := by kernel_rfl

theorem filter_wrong_range : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(RangeError,function(){records.filter(record);}); assert.sameValue(hits,3);"# = some false := by kernel_rfl

theorem filter_wrong_harness : checked r#"assert.sameValue(isConstructor(Number.parseFloat),false,'check helper result');
var more=[1,4,3];
var count=11;
var fn=function(){count+=1;};
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(Test262Error,function(){more.filter(fn);},'allocation should fail');
assert.sameValue(count,11,'check that the callback was skipped');"# = some false := by kernel_rfl

theorem filter_wrong_increment : checked r#"assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(hits,4);"# = some false := by kernel_rfl

theorem filter_wrong_count : checked r#"assert.sameValue(isConstructor(Number.parseFloat),false,'check helper result');
var more=[1,4,3];
var count=11;
var fn=function(){count+=1;};
more.constructor={};
more.constructor[ /* species */ Symbol.species ]=parseFloat;
assert.throws(TypeError,function(){more.filter(fn);},'allocation should fail');
assert.sameValue(count,14,'check that the callback was skipped');"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesProbes.Controls

#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_global
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_alias
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_member
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_reversed
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_decimal
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_comments
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_wrong_probe
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_wrong_member
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_wrong_range
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_wrong_harness
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_wrong_increment
#print axioms JsProof.Test262.SpeciesProbes.Controls.filter_wrong_count
