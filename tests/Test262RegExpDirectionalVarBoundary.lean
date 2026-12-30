import Test262RegExpDirectionalVar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectionalVar.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpDirectionalVar.lexAll s | return false
  return (RegExpDirectionalVar.parse ts).isSome

theorem excluded_no_init : admitted r#"assert.sameValue(pattern.exec("a"),null);var pattern=/b/g;"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var selector=/a/;assert.sameValue(other.exec("b"),null);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var selector=/a/;var ref=selector;assert.sameValue(ref.exec("b"),null);"# = false := by kernel_rfl
theorem excluded_rebind : admitted r#"var rx=/b/;var rx=/c/;assert.sameValue(rx.exec("a"),null);"# = false := by kernel_rfl
theorem excluded_shadow_builtin : admitted r#"var assert=/b/;assert.sameValue(assert.exec("a"),null);"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var rx=/b/g;rx.lastIndex=1;assert.sameValue(rx.exec("b"),null);"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"var rx=/a/;assert.sameValue(rx["exec"]("c"),null);"# = false := by kernel_rfl
theorem excluded_bad_kind : admitted r#"var subject="abc";assert.sameValue(subject.exec("z"),null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_no_init
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_shadow_builtin
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_computed
#print axioms JsProof.Test262.RegExpDirectionalVar.Boundary.excluded_bad_kind

end JsProof.Test262.RegExpDirectionalVar.Boundary
