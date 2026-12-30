import Test262RegExpBufferForms
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferForms.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpBufferForms.lexAll s | return false
  return (RegExpBufferForms.parse ts).isSome

theorem excluded_supplement : admitted r#"/\Aq/u;"# = false := by kernel_rfl
theorem excluded_adjacent : admitted r#"new RegExp("\\z","u").exec("x");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var RegExp; new RegExp("\\Z","u");"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"/\z/u; q;"# = false := by kernel_rfl
theorem excluded_early : admitted r#"/\A/u"# = false := by kernel_rfl
theorem excluded_empty : admitted r#" "# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferForms.Boundary.excluded_supplement
#print axioms JsProof.Test262.RegExpBufferForms.Boundary.excluded_adjacent
#print axioms JsProof.Test262.RegExpBufferForms.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpBufferForms.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpBufferForms.Boundary.excluded_early
#print axioms JsProof.Test262.RegExpBufferForms.Boundary.excluded_empty

end JsProof.Test262.RegExpBufferForms.Boundary
