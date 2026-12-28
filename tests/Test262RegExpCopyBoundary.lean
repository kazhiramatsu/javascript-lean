import Test262RegExpCopy
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCopy.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var a=/x/; var r=new RegExp(b,\"g\");assert(r.global);" = false := by kernel_rfl

theorem excluded_same : accepted "var a=/x/;var a=new RegExp(a);assert(a.test(\"x\"));" = false := by kernel_rfl

theorem excluded_name : accepted "var RegExp=/x/;var a=new RegExp(RegExp);assert(a.test(\"x\"));" = false := by kernel_rfl

theorem excluded_type : accepted "var r=new RegExp(/x/,null);assert(r.global);" = false := by kernel_rfl

theorem excluded_read : accepted "var a=/q/;var b=new RegExp(a);assert(a.test(\"q\"));" = false := by kernel_rfl

theorem excluded_flag : accepted "var a=new RegExp(/x/,\"ii\");assert(a.ignoreCase);" = false := by kernel_rfl

theorem excluded_ctor : accepted "var a=RegExp(/x/);assert(a.test(\"x\"));" = false := by kernel_rfl

theorem excluded_extra : accepted "var a=new RegExp(/x/,\"g\",foo);assert(a.global);" = false := by kernel_rfl

theorem excluded_unsupported : accepted "var q=new RegExp(/q/u);assert(q.test(\"q\"));" = false := by kernel_rfl

end JsProof.Test262.RegExpCopy.Boundary

#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_type
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_read
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_ctor
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCopy.Boundary.excluded_unsupported
