import Test262RegExpWide
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpWide.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_order : accepted "var r=new RegExp(\"b{2,1}\"); assert(!r.test(\"b\"));" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Number=new RegExp(\"A{1}\"); assert(Number.test(\"A\"));" = false := by kernel_rfl

theorem excluded_name : accepted "var RegExp=new RegExp(\"A{1}\"); assert(RegExp.test(\"A\"));" = false := by kernel_rfl

theorem excluded_test : accepted "var assert=new RegExp(\"A{1}\"); assert(assert.test(\"A\"));" = false := by kernel_rfl

theorem excluded_reuse : accepted "var r=new RegExp(\"b{2}\"); assert(!r.test(\"b\")); var r=new RegExp(\"b{1}\"); assert(r.test(\"b\"));" = false := by kernel_rfl

theorem excluded_plus : accepted "var p=new RegExp(\"a{\" + Number.MAX_VALUE + \"}\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_dynamic : accepted "var p=new RegExp(\"a{\" + f() + \"}\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_big : accepted "var p=new RegExp(\"a{9007199254740992}\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_fraction : accepted "var p=new RegExp(\"a{1.5}\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_numeric : accepted "var p=new RegExp(\"a{\" + 3 + \"}\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_nobrace : accepted "var p=new RegExp(\"a{3\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_quantifier : accepted "var p=new RegExp(\"a{3}??\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_omitted : accepted "var p=new RegExp(\"a{,4}\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_flags : accepted "var p=new RegExp(\"a{3}\",\"i\"); assert(!p.test(\"a\"));" = false := by kernel_rfl

theorem excluded_alias : accepted "var p=new RegExp(\"a{3}\"); assert(!q.test(\"a\"));" = false := by kernel_rfl

theorem excluded_suffix : accepted "var p=new RegExp(\"a{3}\"); assert(!p.test(\"a\")); other();" = false := by kernel_rfl

end JsProof.Test262.RegExpWide.Boundary

#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_order
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_test
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_reuse
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_plus
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_big
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_fraction
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_numeric
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_nobrace
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_quantifier
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_omitted
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpWide.Boundary.excluded_suffix
