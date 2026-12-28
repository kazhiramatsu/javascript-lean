import Test262RegExpCompileAlias
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileAlias.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_name : accepted "var assert=/a/; var out=assert.compile(\"\");" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var a=/x/,a=/z/; a.compile();" = false := by kernel_rfl

theorem excluded_undeclared : accepted "var a=/a/; b=a.compile(\"x\");" = false := by kernel_rfl

theorem excluded_future : accepted "var a=/a/; a.compile(b); var b=/b/;" = false := by kernel_rfl

theorem excluded_getter : accepted "var x=/a/; x.compile({get source(){return \"z\";}});" = false := by kernel_rfl

theorem excluded_nested : accepted "var x=/x/; x.compile(x.compile(\"a\"));" = false := by kernel_rfl

theorem excluded_shadow : accepted "var x=/x/,undefined=/a/; x.compile(undefined);" = false := by kernel_rfl

theorem excluded_trailing : accepted "var a=/a/; a.compile(); m();" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileAlias.Boundary

#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_undeclared
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_future
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileAlias.Boundary.excluded_trailing
