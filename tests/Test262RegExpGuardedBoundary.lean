import Test262RegExpGuarded
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGuarded.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpGuarded.lexAll s | return false
  return (RegExpGuarded.parse ts).isSome

theorem excluded_assignment : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; assert.compareArray(["DDQ","DD","Q"],bad.exec("DDQ"));"# = false := by kernel_rfl
theorem excluded_guarded : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue(/h{4}/.test('h'), true); } catch(e) {}"# = false := by kernel_rfl
theorem excluded_handler : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue(/k{14,16}a/.test("kkk"), false); } catch(e) { throw e; }"# = false := by kernel_rfl
theorem excluded_nonempty : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue("".match(/(?:(?=y)).{25,}/ + "a"), null); } catch(e) {}"# = false := by kernel_rfl
theorem excluded_descending : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue(/k{17,16}a/.test("kkk"), false); } catch(e) {}"# = false := by kernel_rfl
theorem excluded_not_literal : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; assert.compareArray(['a'], other.exec("a"));"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue("".match(/(?:(?=y)).{25,}/u + ""), null); } catch(e) {}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_assignment
#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_guarded
#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_handler
#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_nonempty
#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_descending
#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_not_literal
#print axioms JsProof.Test262.RegExpGuarded.Boundary.excluded_flag

end JsProof.Test262.RegExpGuarded.Boundary
