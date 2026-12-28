import Test262RegExpCompileFlags
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileFlags.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_other : accepted "let r = /(?:)/y; r.compile(\"\", \"sgi\"); assert.sameValue(q.flags, \"gis\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "let assert = /(?:)/i; assert.compile(\"\", \"m\"); assert.sameValue(assert.flags, \"m\");" = false := by kernel_rfl

theorem excluded_miss : accepted "let r = /(?:)/y; pat.compile(\"\", \"sgi\"); assert.sameValue(r.flags, \"gis\");" = false := by kernel_rfl

theorem excluded_extra : accepted "let r = /(?:)/y; r.compile(\"\", \"sgi\"); assert.sameValue(r.flags, \"gis\"); r.foo();" = false := by kernel_rfl

theorem excluded_arg : accepted "let r = /(?:)/y; r.compile(\"\", v); assert.sameValue(r.flags, \"gis\");" = false := by kernel_rfl

theorem excluded_effect : accepted "let r = /(?:)/y; r.compile(\"\", \"sgi\"); assert.sameValue(r.flags, call());" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileFlags.Boundary

#print axioms JsProof.Test262.RegExpCompileFlags.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpCompileFlags.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileFlags.Boundary.excluded_miss
#print axioms JsProof.Test262.RegExpCompileFlags.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCompileFlags.Boundary.excluded_arg
#print axioms JsProof.Test262.RegExpCompileFlags.Boundary.excluded_effect
