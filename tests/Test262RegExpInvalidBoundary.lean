import Test262RegExpInvalid
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInvalid.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "assert.throws(SyntaxError,function(){ var RegExp = new RegExp(\"[z-a]\"); });" = false := by kernel_rfl

theorem excluded_type : accepted "assert.throws(Error,function(){ var sample = new RegExp(\"[z-a]\"); });" = false := by kernel_rfl

theorem excluded_syntax : accepted "assert.throws(SyntaxError,function(){ var sample = RegExp(\"[z-a]\"); });" = false := by kernel_rfl

theorem excluded_alias : accepted "assert.throws(SyntaxError,function(){ var sample = new custom(\"[z-a]\"); });" = false := by kernel_rfl

theorem excluded_global : accepted "try { throw new Test262Error(\"unexpected \"+(new RegExp(\"x**\"))); } catch(SyntaxError) {assert.sameValue(SyntaxError instanceof SyntaxError,true,\"syntax\");}" = false := by kernel_rfl

theorem excluded_reference : accepted "try { throw new Test262Error(\"unexpected \"+(new RegExp(\"x**\"))); } catch(issue) {assert.sameValue(other instanceof SyntaxError,true,\"syntax\");}" = false := by kernel_rfl

theorem excluded_line : accepted "try { throw\nnew Test262Error(\"unexpected \"+(new RegExp(\"x**\"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,\"syntax\");}" = false := by kernel_rfl

theorem excluded_comment : accepted "try { throw /*\r\n*/new Test262Error(\"unexpected \"+(new RegExp(\"x**\"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,\"syntax\");}" = false := by kernel_rfl

theorem excluded_handler : accepted "try { throw new Test262Error(\"unexpected \"+(new RegExp(\"x**\"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,false,\"syntax\");}" = false := by kernel_rfl

theorem excluded_tail : accepted "try { throw new Test262Error(\"unexpected \"+(new RegExp(\"x**\"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,\"syntax\");} final();" = false := by kernel_rfl

theorem excluded_exec : accepted "try { throw new Test262Error(\"unexpected \"+(new RegExp(\"x**\").exec(action()))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,\"syntax\");}" = false := by kernel_rfl

theorem excluded_callback : accepted "assert.throws(SyntaxError,function(RegExp){ var sample = new RegExp(\"[z-a]\"); });" = false := by kernel_rfl

end JsProof.Test262.RegExpInvalid.Boundary

#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_type
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_syntax
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_handler
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_exec
#print axioms JsProof.Test262.RegExpInvalid.Boundary.excluded_callback
