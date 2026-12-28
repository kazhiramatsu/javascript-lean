import Test262RegExpSplitEarly
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSplitEarly.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem error_kind : checked r#"var box={get constructor(){throw new Test262Error('stop');}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(box);});"# = some false := by kernel_rfl

theorem error_repeat : checked r#"var box={flags:{toString:function(){throw new Test262Error('stop');}}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(box);});box={flags:Symbol.search};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(box);});"# = some false := by kernel_rfl

theorem error_accessor : checked r#"var box=function(){};Object.defineProperty(box,Symbol.species,{get:function(){throw new Test262Error('stop');}});assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call({constructor:box});});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSplitEarly.Controls

#print axioms JsProof.Test262.RegExpSplitEarly.Controls.error_kind
#print axioms JsProof.Test262.RegExpSplitEarly.Controls.error_repeat
#print axioms JsProof.Test262.RegExpSplitEarly.Controls.error_accessor
