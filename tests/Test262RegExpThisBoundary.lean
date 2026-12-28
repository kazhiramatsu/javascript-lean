import Test262RegExpThis
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpThis.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_arrow : accepted "var target;var cb=()=>{target=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,this);" = false := by kernel_rfl

theorem excluded_directive : accepted "var target;var cb=function(){'use strict';target=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,this);" = false := by kernel_rfl

theorem excluded_other : accepted "var target;var cb=function(){other=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,this);" = false := by kernel_rfl

theorem excluded_argument : accepted "var target;var cb=function(){target=arguments;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,this);" = false := by kernel_rfl

theorem excluded_bound : accepted "var target;var cb=function(){target=this;};/k/[Symbol.replace]('keys',cb.bind(null));assert.sameValue(target,this);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var target;var target=function(){target=this;};/k/[Symbol.replace]('keys',target);assert.sameValue(target,this);" = false := by kernel_rfl

theorem excluded_global : accepted "var target;var cb=function(){target=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,globalThis);" = false := by kernel_rfl

theorem excluded_extra : accepted "var target;var cb=function(){target=this;};/k/[Symbol.replace]('keys',cb);assert.sameValue(target,this);cb();" = false := by kernel_rfl

end JsProof.Test262.RegExpThis.Boundary

#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_arrow
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_directive
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_bound
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpThis.Boundary.excluded_extra
