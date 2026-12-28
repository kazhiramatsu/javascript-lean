import Test262RegExpCompileTraits
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileTraits.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_arity : checked r#"verifyProperty(RegExp.prototype.compile, 'length', { value: 1, writable: false, enumerable: false, configurable: true });"# = some false := by kernel_rfl

theorem wrong_name : checked r#"verifyProperty(RegExp.prototype.compile, 'name', { writable: false, enumerable: false, configurable: true, value: 'test' });"# = some false := by kernel_rfl

theorem wrong_attrs : checked r#"verifyProperty(RegExp.prototype, 'compile', { configurable: false, enumerable: false, writable: true });"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompileTraits.Controls

#print axioms JsProof.Test262.RegExpCompileTraits.Controls.wrong_arity
#print axioms JsProof.Test262.RegExpCompileTraits.Controls.wrong_name
#print axioms JsProof.Test262.RegExpCompileTraits.Controls.wrong_attrs
