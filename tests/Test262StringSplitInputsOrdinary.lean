import Test262StringSplitInputs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitInputs.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitInputs.lexAll s | none
  let c ← StringSplitInputs.parse ts
  return StringSplitInputs.check c

theorem sequential : checked r#"var data = "m:undefined:n";
assert.compareArray(data.split(undefined, 0), []);
assert.compareArray(data.split(undefined, -1), [data]);
assert.compareArray(data.split('undefined', 1), ['m:']);
assert.compareArray(data.split(':', 1), ['m']);
assert.compareArray(data.split(data, 0), []);
assert.compareArray(data.split(undefined, undefined), [data]);
assert.compareArray(data.split(':', 2), ['m', 'undefined']);"# = some true := by kernel_rfl
theorem empty : checked r#"var data = "";
assert.compareArray(data.split(undefined, -3), [data]);"# = some true := by kernel_rfl
theorem code_units : checked r#"var data = "pq";
assert.compareArray(data.split('', 2), ['p','q']);"# = some true := by kernel_rfl
theorem wrap : checked r#"var data = "q~q";
assert.compareArray(data.split('~', 4294967296), []);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSplitInputs.Ordinary.sequential
#print axioms JsProof.Test262.StringSplitInputs.Ordinary.empty
#print axioms JsProof.Test262.StringSplitInputs.Ordinary.code_units
#print axioms JsProof.Test262.StringSplitInputs.Ordinary.wrap

end JsProof.Test262.StringSplitInputs.Ordinary
