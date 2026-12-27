import Test262StringGetter
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringGetter.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effects_throw : checked r#"var n=0;var source={get [Symbol.toPrimitive](){n++;throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.trim.call(source);});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem effects_invalid : checked r#"var count=0;var source={get [Symbol.toPrimitive](){count+=1;return null;},get toString(){count+=1;return 9;},valueOf:undefined};assert.throws(TypeError,function(){String.prototype.trimEnd.call(source);});assert.sameValue(count,2);"# = some true := by kernel_rfl

theorem effects_rejectbefore : checked r#"var n=0;var o={get [Symbol.toPrimitive](){return 9;},get valueOf(){n+=1;return 3;}};assert.throws(TypeError,()=>{String.prototype.toWellFormed.call(o);});assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem effects_inner : checked r#"var n=0;var o={get toString(){n++;return function(){n++;throw new Test262Error();};}};assert.throws(Test262Error,function(){String.prototype.trimStart.call(o);});assert.sameValue(n,2);"# = some true := by kernel_rfl

theorem effects_object : checked r#"var n=0;var o={get toString(){n++;return function(){return {};};},get valueOf(){n++;return function(){return 31;};}};var t=String.prototype.trim.call(o);assert.sameValue(n,2);assert.sameValue(t,'31');"# = some true := by kernel_rfl

theorem effects_wrong : checked r#"var n=0;var o={get toString(){n++;throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.trimStart.call(o);});assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem effects_wrongtype : checked r#"var o={toString:undefined,get valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){String.prototype.trimEnd.call(o);});"# = some false := by kernel_rfl

theorem effects_missinglookup : checked r#"var n=0;var o={get [Symbol.toPrimitive](){n++;return function(){return 'x';};},get toString(){n++;return true;}};var result=String.prototype.isWellFormed.call(o);assert.sameValue(n,2);assert.sameValue(result,true);"# = some false := by kernel_rfl

end JsProof.Test262.StringGetter.Controls

#print axioms JsProof.Test262.StringGetter.Controls.effects_throw
#print axioms JsProof.Test262.StringGetter.Controls.effects_invalid
#print axioms JsProof.Test262.StringGetter.Controls.effects_rejectbefore
#print axioms JsProof.Test262.StringGetter.Controls.effects_inner
#print axioms JsProof.Test262.StringGetter.Controls.effects_object
#print axioms JsProof.Test262.StringGetter.Controls.effects_wrong
#print axioms JsProof.Test262.StringGetter.Controls.effects_wrongtype
#print axioms JsProof.Test262.StringGetter.Controls.effects_missinglookup
