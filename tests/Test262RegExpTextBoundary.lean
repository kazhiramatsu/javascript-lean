import Test262RegExpText
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpText.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var String=String.fromCharCode(0); assert(/x/u.test(String));" = false := by kernel_rfl

theorem excluded_receiver : accepted "var n=Other.fromCharCode(0); assert(/x/u.test(n));" = false := by kernel_rfl

theorem excluded_argument : accepted "var n=String.fromCharCode(0,1); assert(/x/u.test(n));" = false := by kernel_rfl

theorem excluded_expression : accepted "var n=String.fromCharCode(get()); assert(/x/u.test(n));" = false := by kernel_rfl

theorem excluded_unbound : accepted "var mark=String.fromCharCode(65536);\nassert(/\\0/u.test(other));" = false := by kernel_rfl

theorem excluded_nonnumeric : accepted "var mark=String.fromCharCode(65536);\nassert.sameValue(mark.search(/\\0/u),\"0\");" = false := by kernel_rfl

theorem excluded_unsupported : accepted "var mark=String.fromCharCode(65536);\nassert.sameValue(mark.matchAll(/\\0/ug)[0],mark);" = false := by kernel_rfl

theorem excluded_capture : accepted "var mark=String.fromCharCode(65536);\nassert.sameValue(/\\0/u.exec(mark)[1],mark);" = false := by kernel_rfl

theorem excluded_nested : accepted "var mark=String.fromCharCode(65536);\nassert.sameValue(mark.match(/\\0/u)[0],f());" = false := by kernel_rfl

theorem excluded_after : accepted "var mark=String.fromCharCode(65536);\nassert(/./u.test(mark)); mark = \"x\";" = false := by kernel_rfl

end JsProof.Test262.RegExpText.Boundary

#print axioms JsProof.Test262.RegExpText.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_expression
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_nonnumeric
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_unsupported
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpText.Boundary.excluded_after
