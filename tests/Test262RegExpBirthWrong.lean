import Test262RegExpBirth
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBirth.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_alias : checked r#"var left = /a/y; var right = /a/y;
assert.sameValue(left,right,"separate");"# = some false := by kernel_rfl

theorem wrong_global : checked r#"var bound = /a/m;
if (bound.global !== true) { throw new Test262Error("observed " + (bound.global)); }"# = some false := by kernel_rfl

theorem wrong_scope : checked r#"var bound = /(?-i:q)/i;
if (bound.ignoreCase !== false) { throw new Test262Error("observed " + (bound.ignoreCase)); }"# = some false := by kernel_rfl

theorem wrong_prototype : checked r#"if ((/a/ instanceof Function) !== true) { throw new Test262Error("actual " + ((/a/ instanceof Function))); }"# = some false := by kernel_rfl

theorem wrong_later : checked r#"var bound = /x/s;
if (bound.dotAll !== true) { throw new Test262Error("observed " + (bound.dotAll)); }
if (bound.dotAll !== false) { throw new Test262Error("observed " + (bound.dotAll)); }"# = some false := by kernel_rfl

end JsProof.Test262.RegExpBirth.Controls

#print axioms JsProof.Test262.RegExpBirth.Controls.wrong_alias
#print axioms JsProof.Test262.RegExpBirth.Controls.wrong_global
#print axioms JsProof.Test262.RegExpBirth.Controls.wrong_scope
#print axioms JsProof.Test262.RegExpBirth.Controls.wrong_prototype
#print axioms JsProof.Test262.RegExpBirth.Controls.wrong_later
