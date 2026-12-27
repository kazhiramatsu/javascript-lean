import Test262BigIntConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem hooks_counter : checked r#"var count=0;var obj={valueOf:function(){count++;return 0.5;}};assert.throws(RangeError,function(){BigInt(obj);});assert.sameValue(count,1);"# = some true := by kernel_rfl

theorem hooks_counter_wrong : checked r#"var count=0;var obj={valueOf:function(){count++;return 0.5;}};assert.throws(RangeError,function(){BigInt(obj);});assert.sameValue(count,0);"# = some false := by kernel_rfl

theorem hooks_once : checked r#"let init=true;let token={[Symbol.toPrimitive]:function(){if(init){init=false;return '077';}throw new Test262Error('late');},valueOf:function(){return 2;}};assert.sameValue(BigInt(token),77n);assert.sameValue(init,false);assert.throws(Test262Error,function(){BigInt(token);});"# = some true := by kernel_rfl

theorem hooks_exotic_first : checked r#"let init=true;let token={[Symbol.toPrimitive]:function(){if(init){init=false;return '077';}throw new Test262Error('late');},valueOf:function(){return 2;}};assert.sameValue(BigInt(token),2n);"# = some false := by kernel_rfl

theorem hooks_value_of : checked r#"assert.sameValue(BigInt({toString:function(){throw new Test262Error();},valueOf:function(){return '10';}}),10n);"# = some true := by kernel_rfl

theorem hooks_fallback : checked r#"assert.sameValue(BigInt({toString:function(){return '0o77';}}),63n);"# = some true := by kernel_rfl

theorem hooks_no_retry : checked r#"assert.throws(Test262Error,function(){BigInt({valueOf:function(){throw new Test262Error();},toString:function(){return 9;}});});"# = some true := by kernel_rfl

theorem hooks_syntax : checked r#"assert.throws(SyntaxError,function(){BigInt({valueOf:function(){return '1.2';}});});"# = some true := by kernel_rfl

theorem hooks_direct : checked r#"assert.sameValue(BigInt({valueOf:function(){return 3;}}),3n);"# = some true := by kernel_rfl

theorem hooks_wrong : checked r#"assert.throws(RangeError,function(){BigInt({valueOf:function(){return '1.2';}});});"# = some false := by kernel_rfl

end JsProof.Test262.BigIntConversion.Controls

#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_counter
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_counter_wrong
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_once
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_exotic_first
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_value_of
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_fallback
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_no_retry
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_syntax
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_direct
#print axioms JsProof.Test262.BigIntConversion.Controls.hooks_wrong
