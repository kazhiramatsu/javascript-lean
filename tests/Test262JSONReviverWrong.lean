import Test262JSONReviver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReviver.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReviver.lexAll s | none
  let c ← JSONReviver.parse ts
  return JSONReviver.check c

theorem parent_first : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"z":[1]}', visit); assert.compareArray(seen, ["z","0",""]);"# = some false := by kernel_rfl
theorem repeated : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"b":0,"b":4}', visit); assert.compareArray(seen, ["b","b",""]);"# = some false := by kernel_rfl
theorem missing_root : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('[]', visit); assert.compareArray(seen, []);"# = some false := by kernel_rfl
theorem string_first : checked r#"var seen = []; function visit(name, val) { seen.push(name); return val; } JSON.parse('{"a":2,"1":3}', visit); assert.compareArray(seen, ["a","1",""]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONReviver.Wrong.parent_first
#print axioms JsProof.Test262.JSONReviver.Wrong.repeated
#print axioms JsProof.Test262.JSONReviver.Wrong.missing_root
#print axioms JsProof.Test262.JSONReviver.Wrong.string_first

end JsProof.Test262.JSONReviver.Wrong
