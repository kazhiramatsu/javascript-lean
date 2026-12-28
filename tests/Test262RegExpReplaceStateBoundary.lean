import Test262RegExpReplaceState
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceState.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_helper : accepted "var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'kz');assert.sameValue(needle.lastIndex,2);fake();" = false := by kernel_rfl

theorem excluded_name : accepted "var RegExp=/h/y;RegExp.lastIndex=1;assert.sameValue(RegExp[Symbol.replace]('kh','z'),'kz');assert.sameValue(RegExp.lastIndex,2);" = false := by kernel_rfl

theorem excluded_calls : accepted "var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh',make()),'kz');assert.sameValue(needle.lastIndex,2);" = false := by kernel_rfl

theorem excluded_method : accepted "var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.search]('kh','z'),'kz');assert.sameValue(needle.lastIndex,2);" = false := by kernel_rfl

theorem excluded_noUse : accepted "var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle.lastIndex,1);" = false := by kernel_rfl

theorem excluded_noCheck : accepted "var needle=/./g;needle.lastIndex=1;needle[Symbol.replace]('kh','z');" = false := by kernel_rfl

theorem excluded_extra : accepted "var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z',0),'kz');assert.sameValue(needle.lastIndex,2);" = false := by kernel_rfl

theorem excluded_callShape : accepted "var needle=/./;needle.exec=function(x){throw new Test262Error('trap');};var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'kz');assert.sameValue(needle.lastIndex,2);" = false := by kernel_rfl

theorem excluded_rebind : accepted "var Object=function(){throw new Test262Error('trap');};var needle=/./g;Object.defineProperty(needle,'unicode',{get:fail});var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'kz');assert.sameValue(needle.lastIndex,2);" = false := by kernel_rfl

theorem excluded_eval : accepted "var needle=/h/y;needle.lastIndex=1;assert.sameValue(needle[Symbol.replace]('kh','z'),'kz');assert.sameValue(needle.lastIndex,2);eval('');" = false := by kernel_rfl

end JsProof.Test262.RegExpReplaceState.Boundary

#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_helper
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_calls
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_noUse
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_noCheck
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_callShape
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpReplaceState.Boundary.excluded_eval
