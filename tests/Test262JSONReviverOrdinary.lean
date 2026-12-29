import Test262JSONReviver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReviver.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReviver.lexAll s | none
  let c ← JSONReviver.parse ts
  return JSONReviver.check c

theorem nested_keys : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"z":[true],"a":0}', visit); assert.compareArray(seen, ["0","z","a",""]);"# = some true := by kernel_rfl
theorem replacement : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"b":4,"a":3,"b":5}', visit); assert.compareArray(seen, ["b","a",""]);"# = some true := by kernel_rfl
theorem index_order : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"02":9,"2":1,"0":2}', visit); assert.compareArray(seen, ["0","2","02",""]);"# = some true := by kernel_rfl
theorem empty_key : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"":null}', visit); assert.compareArray(seen, ["",""]);"# = some true := by kernel_rfl
theorem primitive_error : checked r#"assert.throws(Test262Error, function(){ JSON.parse('false', function(){ throw new Test262Error(); }); });"# = some true := by kernel_rfl
theorem postorder_error : checked r#"assert.throws(Test262Error, function(){ JSON.parse('{"a":4}', function(){ throw new Test262Error(); }); });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONReviver.Ordinary.nested_keys
#print axioms JsProof.Test262.JSONReviver.Ordinary.replacement
#print axioms JsProof.Test262.JSONReviver.Ordinary.index_order
#print axioms JsProof.Test262.JSONReviver.Ordinary.empty_key
#print axioms JsProof.Test262.JSONReviver.Ordinary.primitive_error
#print axioms JsProof.Test262.JSONReviver.Ordinary.postorder_error

end JsProof.Test262.JSONReviver.Ordinary
