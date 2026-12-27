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

theorem effects_observe : checked r#"var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};BigInt.asIntN(left,right);assert.sameValue(ticks,2);"# = some true := by kernel_rfl

theorem effects_right_first : checked r#"var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};BigInt.asIntN(left,right);assert.sameValue(ticks,1);"# = some false := by kernel_rfl

theorem effects_count_zero : checked r#"var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks++;return 0;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 1n;}};assert.sameValue(BigInt.asIntN(left,right),0n);assert.sameValue(ticks,2);"# = some true := by kernel_rfl

theorem effects_short : checked r#"var ticks=0;var left={valueOf(){assert.sameValue(ticks,0);ticks++;return -1;}};var right={valueOf(){assert.sameValue(ticks,1);ticks++;return 2n;}};assert.throws(RangeError,function(){BigInt.asIntN(left,right);});assert.sameValue(ticks,1);"# = some true := by kernel_rfl

theorem effects_syntax : checked r#"var ticks=0;var right={valueOf(){assert.sameValue(ticks,0);ticks++;return '2e3';}};assert.throws(SyntaxError,function(){BigInt.asIntN(0,right);});assert.sameValue(ticks,1);"# = some true := by kernel_rfl

theorem effects_syntax_wrong : checked r#"var ticks=0;var right={valueOf(){assert.sameValue(ticks,0);ticks++;return '2e3';}};assert.throws(SyntaxError,function(){BigInt.asIntN(0,right);});assert.sameValue(ticks,0);"# = some false := by kernel_rfl

theorem effects_typeof : checked r#"assert.sameValue(typeof BigInt,'function');assert.sameValue(typeof BigInt.asUintN,'function');assert.sameValue(BigInt.asIntN(3,10n),2n);"# = some true := by kernel_rfl

theorem effects_type_wrong : checked r#"assert.sameValue(typeof BigInt,'object');assert.sameValue(BigInt.asIntN(3,10n),2n);"# = some false := by kernel_rfl

end JsProof.Test262.BigIntWidth.Controls

#print axioms JsProof.Test262.BigIntWidth.Controls.effects_observe
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_right_first
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_count_zero
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_short
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_syntax
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_syntax_wrong
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_typeof
#print axioms JsProof.Test262.BigIntWidth.Controls.effects_type_wrong
