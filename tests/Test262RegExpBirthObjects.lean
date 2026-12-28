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

theorem objects_twin : checked r#"var left = /a/; var right = /a/;
assert.notSameValue(left,right,"separate");"# = some true := by kernel_rfl

theorem objects_constructor : checked r#"var left = new RegExp("a"); var right = /a/;
assert.notSameValue(left,right,"separate");"# = some true := by kernel_rfl

theorem objects_proto : checked r#"if ((/b/ instanceof Object) !== true) { throw new Test262Error("actual " + ((/b/ instanceof Object))); }"# = some true := by kernel_rfl

theorem objects_instance : checked r#"if ((/xx+/g instanceof RegExp) !== true) { throw new Test262Error("actual " + ((/xx+/g instanceof RegExp))); }"# = some true := by kernel_rfl

theorem objects_function : checked r#"if ((/a/ instanceof Function) !== false) { throw new Test262Error("actual " + ((/a/ instanceof Function))); }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBirth.Controls

#print axioms JsProof.Test262.RegExpBirth.Controls.objects_twin
#print axioms JsProof.Test262.RegExpBirth.Controls.objects_constructor
#print axioms JsProof.Test262.RegExpBirth.Controls.objects_proto
#print axioms JsProof.Test262.RegExpBirth.Controls.objects_instance
#print axioms JsProof.Test262.RegExpBirth.Controls.objects_function
