import Test262StringNonCallable
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNonCallable.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem nullish : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(null);" = false := by kernel_rfl

theorem fallback : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(undefined);" = false := by kernel_rfl

theorem args : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase({}, 1);" = false := by kernel_rfl

theorem invalid : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ii;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem skip : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/i;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem different : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.match,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem rebound : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(Symbol){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return Symbol;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem hoist : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function TypeError(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}TypeError(Symbol());" = false := by kernel_rfl

theorem stale : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return times;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem method : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(obj,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem line : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times\n++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem return_line : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return\nitem;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());" = false := by kernel_rfl

theorem miss : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());sideEffect();" = false := by kernel_rfl

end JsProof.Test262.StringNonCallable.Boundary

#print axioms JsProof.Test262.StringNonCallable.Boundary.nullish
#print axioms JsProof.Test262.StringNonCallable.Boundary.fallback
#print axioms JsProof.Test262.StringNonCallable.Boundary.args
#print axioms JsProof.Test262.StringNonCallable.Boundary.invalid
#print axioms JsProof.Test262.StringNonCallable.Boundary.skip
#print axioms JsProof.Test262.StringNonCallable.Boundary.different
#print axioms JsProof.Test262.StringNonCallable.Boundary.rebound
#print axioms JsProof.Test262.StringNonCallable.Boundary.hoist
#print axioms JsProof.Test262.StringNonCallable.Boundary.stale
#print axioms JsProof.Test262.StringNonCallable.Boundary.method
#print axioms JsProof.Test262.StringNonCallable.Boundary.line
#print axioms JsProof.Test262.StringNonCallable.Boundary.return_line
#print axioms JsProof.Test262.StringNonCallable.Boundary.miss
#print axioms JsProof.Test262.StringNonCallable.Boundary.tail
