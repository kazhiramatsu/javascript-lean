import Test262RegExpOutput
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpOutput.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_name : accepted "var Object = new RegExp(\"a\").exec(\"a\")[0];assert.sameValue(Object,\"a\");" = false := by kernel_rfl

theorem excluded_assertion : accepted "var assert = new RegExp(\"a\").exec(\"a\")[0];assert.sameValue(assert,\"a\");" = false := by kernel_rfl

theorem excluded_alias : accepted "var out = new RegExp(\"a\").exec(\"a\")[0];assert.sameValue(other,\"a\");" = false := by kernel_rfl

theorem excluded_construct : accepted "var out = RegExp(\"a\").exec(\"a\")[0];assert.sameValue(out,\"a\");" = false := by kernel_rfl

theorem excluded_effect : accepted "var out = new RegExp(\"a\").exec(fn())[0];assert.sameValue(out,\"a\");" = false := by kernel_rfl

theorem excluded_flags : accepted "var out = new RegExp(\"a\",\"gg\").exec(\"a\")[0];assert.sameValue(out,\"a\");" = false := by kernel_rfl

theorem excluded_invalid : accepted "var out = new RegExp(\"a(\").exec(\"a\")[0];assert.sameValue(out,\"a\");" = false := by kernel_rfl

theorem excluded_suffix : accepted "var out = new RegExp(\"a\").exec(\"a\")[0];assert.sameValue(out,\"a\");foo();" = false := by kernel_rfl

theorem excluded_index : accepted "var out = new RegExp(\"(a)\").exec(\"a\")[1];assert.sameValue(out,\"a\");" = false := by kernel_rfl

theorem excluded_rebind : accepted "var s=\"xa\";var r=new RegExp(\"a\");var s=true;s=r.exec(s).toString() === \"a\";assert(s);" = false := by kernel_rfl

theorem excluded_loose : accepted "var s=\"xa\";var r=new RegExp(\"a\");var ok=true;ok=r.exec(s).toString() == \"a\";assert(ok);" = false := by kernel_rfl

theorem excluded_apart : accepted "var s=\"xa\";var r=new RegExp(\"a\");var ok=true;ok=r.exec(s).toString() = = = \"a\";assert(ok);" = false := by kernel_rfl

end JsProof.Test262.RegExpOutput.Boundary

#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_assertion
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_construct
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_effect
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpOutput.Boundary.excluded_apart
