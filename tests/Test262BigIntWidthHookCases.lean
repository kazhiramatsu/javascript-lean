import Test262BigIntWidth
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntWidth.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem hooks_primitive : checked r#"function stop(){throw new Test262Error();}function Mine(){}assert.sameValue(BigInt.asIntN(2,{[Symbol.toPrimitive]:function(){return '1';},valueOf:stop,toString:stop}),1n);"# = some true := by kernel_rfl

theorem hooks_retry : checked r#"assert.sameValue(BigInt.asUintN(4,{valueOf:function(){return {};},toString:function(){return '3';}}),3n);"# = some true := by kernel_rfl

theorem hooks_ignored_exotic : checked r#"assert.sameValue(BigInt.asIntN({[Symbol.toPrimitive]:null,valueOf:function(){return 3;}},10n),2n);"# = some true := by kernel_rfl

theorem hooks_nonfunction : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(3,{[Symbol.toPrimitive]:1,valueOf:function(){return 2n;}});});"# = some true := by kernel_rfl

theorem hooks_object : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(3,{[Symbol.toPrimitive]:function(){return {};}});});"# = some true := by kernel_rfl

theorem hooks_missing : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(3,{valueOf:null,toString:{}});});"# = some true := by kernel_rfl

theorem hooks_abrupt : checked r#"function stop(){throw new Test262Error();}function Mine(){}assert.throws(Mine,function(){BigInt.asIntN(1,{valueOf:function(){throw new Mine();}});});"# = some true := by kernel_rfl

theorem hooks_wrong_error : checked r#"function stop(){throw new Test262Error();}function Mine(){}assert.throws(TypeError,function(){BigInt.asIntN(1,{valueOf:function(){throw new Mine();}});});"# = some false := by kernel_rfl

theorem hooks_early : checked r#"function stop(){throw new Test262Error();}function Mine(){}assert.throws(RangeError,function(){BigInt.asIntN(-1,{valueOf:function(){throw new Mine();}});});"# = some true := by kernel_rfl

theorem hooks_wrong : checked r#"function stop(){throw new Test262Error();}function Mine(){}assert.throws(Mine,function(){BigInt.asIntN(-1,{valueOf:function(){throw new Mine();}});});"# = some false := by kernel_rfl

end JsProof.Test262.BigIntWidth.Controls

#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_primitive
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_retry
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_ignored_exotic
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_nonfunction
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_object
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_missing
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_abrupt
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_wrong_error
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_early
#print axioms JsProof.Test262.BigIntWidth.Controls.hooks_wrong
