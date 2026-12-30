import Test262StringLocaleLegacy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleLegacy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleLegacy.lexAll s | return false
  return (StringLocaleLegacy.parse ts).isSome

theorem excluded_ordinary : admitted r#"if ("AB".toLowerCase() !== "ab") { throw new Test262Error('check'); }"# = false := by kernel_rfl
theorem excluded_explicit : admitted r#"if ("AB".toLocaleLowerCase('en-US') !== "ab") { throw new Test262Error('check'); }"# = false := by kernel_rfl
theorem excluded_set : admitted r#"Number.prototype.toLocaleLowerCase = String.prototype.toLocaleUpperCase;
if (Infinity.toLocaleLowerCase() !== "infinity") { throw new Test262Error('check'); }"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"if ("AB".toLocaleLowerCase() !== "ab") { throw new Test262Error('check'); } print(1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String = 'x'; if ("AB".toLocaleLowerCase() !== "ab") { throw new Test262Error('check'); }"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"if ("AB".toLocaleLowerCase() !== "ab") { return 'x'; }"# = false := by kernel_rfl
theorem excluded_truthy : admitted r#"if ("AB".toLocaleLowerCase() != "ab") { throw new Test262Error('check'); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_ordinary
#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_explicit
#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_set
#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_outside
#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.excluded_truthy

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleLegacy.lexAll s | none
  let p ← StringLocaleLegacy.parse ts
  return StringLocaleLegacy.check p

theorem unobserved_subject :
    checked r#"if ("Outside".toLocaleLowerCase() !== "outside") { throw new Test262Error("x"); }"# =
      some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleLegacy.Boundary.unobserved_subject

end JsProof.Test262.StringLocaleLegacy.Boundary
