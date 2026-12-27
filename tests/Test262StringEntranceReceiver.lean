import Test262StringEntrance
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringEntrance.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem receiver_symbol : checked r#"var token=Symbol('x');assert.throws(TypeError,function(){String.prototype.toUpperCase.call(token);});"# = some true := by kernel_rfl

theorem receiver_empty_methods : checked r#"assert.throws(TypeError,function(){String.prototype.toLowerCase.call({valueOf:undefined,toString:undefined});});"# = some true := by kernel_rfl

theorem receiver_throw : checked r#"var v={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.normalize.call(v);});"# = some true := by kernel_rfl

theorem receiver_replace : checked r#"assert.throws(TypeError,function(){String.prototype.replace.call(Symbol('x'));});"# = some true := by kernel_rfl

theorem receiver_hook : checked r#"assert.throws(Test262Error,function(){String.prototype.replaceAll.call({[Symbol.toPrimitive](){throw new Test262Error();}});});"# = some true := by kernel_rfl

theorem receiver_wrong : checked r#"var token=Symbol('x');assert.throws(RangeError,function(){String.prototype.toUpperCase.call(token);});"# = some false := by kernel_rfl

theorem receiver_no_throw : checked r#"assert.throws(TypeError,function(){String.prototype.toLowerCase.call('Aa');});"# = some false := by kernel_rfl

theorem receiver_null : checked r#"assert.throws(TypeError,function(){String.prototype.normalize.call(null,'unsupported');});"# = some true := by kernel_rfl

end JsProof.Test262.StringEntrance.Controls

#print axioms JsProof.Test262.StringEntrance.Controls.receiver_symbol
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_empty_methods
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_throw
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_replace
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_hook
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_wrong
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_no_throw
#print axioms JsProof.Test262.StringEntrance.Controls.receiver_null
