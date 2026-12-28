import Test262RegExpSubstitution
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSubstitution.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_extra : accepted "assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](\"XrtvZ\", \"$1$2$3-$4\"), \"Xtv-$4Z\");unused();" = false := by kernel_rfl

theorem excluded_third : accepted "assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](\"XrtvZ\", \"$1$2$3-$4\", 1), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.sameValue(/r(t)(u)?(.)/xy[Symbol.replace](\"XrtvZ\", \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_bind : accepted "var Symbol={valueOf:function(){throw new Test262Error('order');},toString:function(){return 'pq';}};assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](\"XrtvZ\", \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_method : accepted "assert.sameValue(/r(t)(u)?(.)/[Symbol.match](\"XrtvZ\", \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_symbol : accepted "assert.sameValue(/r(t)(u)?(.)/[other.replace](\"XrtvZ\", \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_unknown : accepted "assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](extra, \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_functionArg : accepted "assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](make(), \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_callback : accepted "assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](function(){}, \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

theorem excluded_poisoned : accepted "var part={valueOf:function(){throw new Test262Error('order');},toString:function(){return\n'pq';}};assert.sameValue(/r(t)(u)?(.)/[Symbol.replace](\"XrtvZ\", \"$1$2$3-$4\"), \"Xtv-$4Z\");" = false := by kernel_rfl

end JsProof.Test262.RegExpSubstitution.Boundary

#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_third
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_bind
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_functionArg
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_callback
#print axioms JsProof.Test262.RegExpSubstitution.Boundary.excluded_poisoned
