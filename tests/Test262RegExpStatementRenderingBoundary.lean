import Test262RegExpStatementRendering
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStatementRendering.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var out = eval('function out() {}/5/;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, '');\nassert.sameValue(out.toString(), \"/5/\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp = eval('{}/6/g;');\nassert.sameValue(Object.getPrototypeOf(RegExp), RegExp.prototype);\nassert.sameValue(RegExp.flags, 'g');\nassert.sameValue(RegExp.toString(), \"/6/g\");" = false := by kernel_rfl

theorem excluded_compile : accepted "var out = (0,eval)('{}/6/g;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, 'g');\nassert.sameValue(out.toString(), \"/6/g\");" = false := by kernel_rfl

theorem excluded_multi : accepted "var out = eval('{}/22/g;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, 'g');\nassert.sameValue(out.toString(), \"/22/g\");" = false := by kernel_rfl

theorem excluded_flag : accepted "var out = eval('{}/8/m;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, 'm');\nassert.sameValue(out.toString(), \"/8/m\");" = false := by kernel_rfl

theorem excluded_member : accepted "var out = eval('{}/6/g;');\nassert.sameValue(Object.getOwnPropertyNames(out), RegExp.prototype);\nassert.sameValue(out.flags, 'g');\nassert.sameValue(out.toString(), \"/6/g\");" = false := by kernel_rfl

theorem excluded_body : accepted "var out = eval('function temp(){return 2;}/5/;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, '');\nassert.sameValue(out.toString(), \"/5/\");" = false := by kernel_rfl

theorem excluded_label : accepted "var out = eval('{entry:1}/3/;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, '');\nassert.sameValue(out.toString(), \"/3/\");" = false := by kernel_rfl

theorem excluded_extra : accepted "var out = eval('{}/6/g;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, 'g');\nassert.sameValue(out.toString(), \"/6/g\"); throw out;" = false := by kernel_rfl

theorem excluded_stale : accepted "var out = eval('{}/6/g;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(other.flags, 'g');\nassert.sameValue(out.toString(), \"/6/g\");" = false := by kernel_rfl

theorem excluded_slash : accepted "var out = eval('{}/6/g');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, 'g');\nassert.sameValue(out.toString(), \"/6/g\");" = false := by kernel_rfl

theorem excluded_directive : accepted "var out = eval('\"use strict\";{}/2/;');\nassert.sameValue(Object.getPrototypeOf(out), RegExp.prototype);\nassert.sameValue(out.flags, '');\nassert.sameValue(out.toString(), \"/2/\");" = false := by kernel_rfl

end JsProof.Test262.RegExpStatementRendering.Boundary

#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_compile
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_multi
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_member
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_label
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_stale
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_slash
#print axioms JsProof.Test262.RegExpStatementRendering.Boundary.excluded_directive
