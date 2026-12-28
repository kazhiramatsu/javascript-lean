import Test262RegExpSplitForeign
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitForeign.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_factory : accepted "var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);" = false := by kernel_rfl

theorem excluded_capture : accepted "var sandbox=$262.createRealm().global;sandbox.Other=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);" = false := by kernel_rfl

theorem excluded_variable : accepted "var sandbox=$262.createRealm().global;sandbox.seen=null;var input=new sandbox.Function('seen=this;return /x/y;');input.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=input;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);" = false := by kernel_rfl

theorem excluded_method : accepted "var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.split]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);" = false := by kernel_rfl

theorem excluded_reference : accepted "var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;rx[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);" = false := by kernel_rfl

theorem excluded_trailing : accepted "var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getPrototypeOf(sandbox.seen),sandbox.Object.prototype);false;" = false := by kernel_rfl

theorem excluded_probe : accepted "var sandbox=$262.createRealm().global;sandbox.seen=null;var Tool=new sandbox.Function('seen=this;return /x/y;');Tool.prototype=null;var input=/z/g;input.constructor=function(){};input.constructor[Symbol.species]=Tool;input[Symbol.split]();assert.sameValue(Object.getOwnPropertyNames(sandbox.seen),sandbox.Object.prototype);" = false := by kernel_rfl

end JsProof.Test262.RegExpSplitForeign.Boundary

#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_factory
#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_variable
#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpSplitForeign.Boundary.excluded_probe
