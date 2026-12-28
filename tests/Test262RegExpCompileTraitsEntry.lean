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

theorem entry_callable : checked r#"verifyProperty(RegExp.prototype, 'compile', { writable: true, configurable: true, enumerable: false });"# = some true := by kernel_rfl

theorem entry_arity : checked r#"verifyProperty(RegExp.prototype.compile, 'length', { value: 2, enumerable: false, configurable: true, writable: false });"# = some true := by kernel_rfl

theorem entry_name : checked r#"verifyProperty(RegExp.prototype.compile, 'name', { value: "compile", configurable: true, enumerable: false, writable: false });"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileTraits.Controls

#print axioms JsProof.Test262.RegExpCompileTraits.Controls.entry_callable
#print axioms JsProof.Test262.RegExpCompileTraits.Controls.entry_arity
#print axioms JsProof.Test262.RegExpCompileTraits.Controls.entry_name
