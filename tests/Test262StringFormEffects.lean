import Test262StringForm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringForm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effects_symbol : checked r#"assert.throws(TypeError,function(){String.prototype.trimStart.call(Symbol());});"# = some true := by kernel_rfl

theorem effects_order : checked r#"var k=0;var o={toString:function(){return '  Q ';},valueOf:function(){k++;return 1;}};assert.sameValue(String.prototype.trimEnd.call(o),'  Q');assert.sameValue(k,0);"# = some true := by kernel_rfl

theorem effects_throw : checked r#"var k=0;var o={[Symbol.toPrimitive]:function(){k++;throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.trimStart.call(o);});assert.sameValue(k,1);"# = some true := by kernel_rfl

theorem effects_bad : checked r#"var o={toString:undefined,valueOf:undefined};assert.throws(TypeError,function(){String.prototype.toWellFormed.call(o);});"# = some true := by kernel_rfl

theorem effects_nullish : checked r#"assert.throws(TypeError,function(){String.prototype.isWellFormed.call(null);});"# = some true := by kernel_rfl

theorem effects_box : checked r#"assert.sameValue(String.prototype.trim.call(new String('  Q  ')),'Q');"# = some true := by kernel_rfl

theorem effects_wrong : checked r#"var o={[Symbol.toPrimitive]:function(){return {};}};assert.throws(Test262Error,function(){String.prototype.trim.call(o);});"# = some false := by kernel_rfl

theorem effects_tick : checked r#"var k=0;var o={toString:function(){k++;throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.trimEnd.call(o);});assert.sameValue(k,0);"# = some false := by kernel_rfl

end JsProof.Test262.StringForm.Controls

#print axioms JsProof.Test262.StringForm.Controls.effects_symbol
#print axioms JsProof.Test262.StringForm.Controls.effects_order
#print axioms JsProof.Test262.StringForm.Controls.effects_throw
#print axioms JsProof.Test262.StringForm.Controls.effects_bad
#print axioms JsProof.Test262.StringForm.Controls.effects_nullish
#print axioms JsProof.Test262.StringForm.Controls.effects_box
#print axioms JsProof.Test262.StringForm.Controls.effects_wrong
#print axioms JsProof.Test262.StringForm.Controls.effects_tick
