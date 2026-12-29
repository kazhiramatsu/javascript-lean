import Test262JSONRaw
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRaw.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRaw.lexAll s | none
  let c ← JSONRaw.parse ts
  return JSONRaw.check c

theorem whitespace : checked r#"const ws=[' ','\r'];for(const pad of ws){assert.throws(SyntaxError,()=>{JSON.rawJSON(`${pad}false`);});assert.throws(SyntaxError,()=>{JSON.rawJSON(`77${pad}`);});}"# = some true := by kernel_rfl
theorem symbol_cast : checked r#"assert.throws(TypeError,()=>{JSON.rawJSON(Symbol());});"# = some true := by kernel_rfl
theorem empty_literals : checked r#"assert.throws(SyntaxError,()=>{JSON.rawJSON({});});assert.throws(SyntaxError,()=>{JSON.rawJSON([]);});"# = some true := by kernel_rfl
theorem malformed : checked r#"assert.throws(SyntaxError,()=>{JSON.rawJSON('01');});assert.throws(SyntaxError,()=>{JSON.rawJSON('1,1');});"# = some true := by kernel_rfl
theorem containers : checked r#"assert.throws(SyntaxError,()=>{JSON.rawJSON('[true]');});assert.throws(SyntaxError,()=>{JSON.rawJSON('{"x":0}');});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONRaw.Ordinary.whitespace
#print axioms JsProof.Test262.JSONRaw.Ordinary.symbol_cast
#print axioms JsProof.Test262.JSONRaw.Ordinary.empty_literals
#print axioms JsProof.Test262.JSONRaw.Ordinary.malformed
#print axioms JsProof.Test262.JSONRaw.Ordinary.containers

end JsProof.Test262.JSONRaw.Ordinary
