import Test262StringCaseProjection
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCaseProjection.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem independent : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==goal[1]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}" = false := by kernel_rfl

theorem other : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==actual[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}" = false := by kernel_rfl

theorem negative : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[-1]!==goal[-1]){throw new Test262Error('expected '+goal[-1]+' got '+actual[-1]);}" = false := by kernel_rfl

theorem too_large : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[9007199254740992]!==goal[9007199254740992]){throw new Test262Error('expected '+goal[9007199254740992]+' got '+actual[9007199254740992]);}" = false := by kernel_rfl

theorem wrong_field : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.index){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}" = false := by kernel_rfl

theorem dynamic : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input()){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}" = false := by kernel_rfl

theorem nested : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==goal[0]){throw new Test262Error('expected '+probe()+goal[0]+' got '+actual[0]);}" = false := by kernel_rfl

theorem shadow : accepted "var actual=''.toLowerCase();\nvar actual='';\nif(actual.length!==actual.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==actual.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==actual.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==actual[0]){throw new Test262Error('expected '+actual[0]+' got '+actual[0]);}" = false := by kernel_rfl

theorem repeated : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nif(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}actual='other';" = false := by kernel_rfl

theorem no_fields : accepted "var actual=''.toLowerCase();\nvar goal='';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}" = false := by kernel_rfl

end JsProof.Test262.StringCaseProjection.Boundary

#print axioms JsProof.Test262.StringCaseProjection.Boundary.independent
#print axioms JsProof.Test262.StringCaseProjection.Boundary.other
#print axioms JsProof.Test262.StringCaseProjection.Boundary.negative
#print axioms JsProof.Test262.StringCaseProjection.Boundary.too_large
#print axioms JsProof.Test262.StringCaseProjection.Boundary.wrong_field
#print axioms JsProof.Test262.StringCaseProjection.Boundary.dynamic
#print axioms JsProof.Test262.StringCaseProjection.Boundary.nested
#print axioms JsProof.Test262.StringCaseProjection.Boundary.shadow
#print axioms JsProof.Test262.StringCaseProjection.Boundary.repeated
#print axioms JsProof.Test262.StringCaseProjection.Boundary.no_fields
