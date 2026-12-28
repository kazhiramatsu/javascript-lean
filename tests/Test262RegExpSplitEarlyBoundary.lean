import Test262RegExpSplitEarly
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitEarly.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var Symbol={flags:{toString:function(){throw new Test262Error('stop');}}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(Symbol);});Symbol={flags:Symbol.search};assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(Symbol);});" = false := by kernel_rfl

theorem excluded_global : accepted "var assert={flags:{toString:function(){throw new Test262Error('stop');}}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(assert);});assert={flags:Symbol.search};assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(assert);});" = false := by kernel_rfl

theorem excluded_target : accepted "var box=function(){};Object.defineProperty(other,Symbol.species,{get:function(){throw new Test262Error('stop');}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call({constructor:box});});" = false := by kernel_rfl

theorem excluded_method : accepted "var box=function(){};Object.defineProperty(box,Symbol.split,{get:function(){throw new Test262Error('stop');}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call({constructor:box});});" = false := by kernel_rfl

theorem excluded_argument : accepted "var box=function(){};Object.defineProperty(box,Symbol.species,{get:function(){throw new Test262Error('stop');}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(box);});" = false := by kernel_rfl

theorem excluded_thrown : accepted "var box={get constructor(){throw new TypeError('stop');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(box);});" = false := by kernel_rfl

theorem excluded_unused : accepted "var box={flags:{toString:function(){throw new Test262Error('stop');}}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(box);});box={flags:Symbol.search};assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(box);});false;" = false := by kernel_rfl

theorem excluded_extra : accepted "var box={get constructor(){throw new Test262Error('stop');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(box,42);});" = false := by kernel_rfl

end JsProof.Test262.RegExpSplitEarly.Boundary

#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_thrown
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_unused
#print axioms JsProof.Test262.RegExpSplitEarly.Boundary.excluded_extra
