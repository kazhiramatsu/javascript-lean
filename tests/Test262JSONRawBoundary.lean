import Test262JSONRaw
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRaw.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONRaw.lexAll s | return false
  return (JSONRaw.parse ts).isSome

theorem excluded_bad_value : admitted r#"const ws=[' ','\r'];for(const pad of ws){assert.throws(SyntaxError,()=>{JSON.rawJSON(`${ws}false`);});assert.throws(SyntaxError,()=>{JSON.rawJSON(`77${pad}`);});}"# = false := by kernel_rfl
theorem excluded_elision : admitted r#"const ws=[' ' ,,'\r'];for(const pad of ws){assert.throws(SyntaxError,()=>{JSON.rawJSON(`${pad}false`);});assert.throws(SyntaxError,()=>{JSON.rawJSON(`77${pad}`);});}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"assert.throws(SyntaxError,()
=>{JSON.rawJSON(undefined);});"# = false := by kernel_rfl
theorem excluded_call : admitted r#"assert.throws(SyntaxError,()=>{JSON.rawJSON(getValue());});"# = false := by kernel_rfl
theorem excluded_bad_loop : admitted r#"const ws=[' ','\r'];for(const ws of ws){assert.throws(SyntaxError,()=>{JSON.rawJSON(`${pad}false`);});assert.throws(SyntaxError,()=>{JSON.rawJSON(`77${pad}`);});}"# = false := by kernel_rfl
theorem excluded_template : admitted r#"assert.throws(SyntaxError,()=>{JSON.rawJSON(`a${x}b`);});"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONRaw.Boundary.excluded_bad_value
#print axioms JsProof.Test262.JSONRaw.Boundary.excluded_elision
#print axioms JsProof.Test262.JSONRaw.Boundary.excluded_line
#print axioms JsProof.Test262.JSONRaw.Boundary.excluded_call
#print axioms JsProof.Test262.JSONRaw.Boundary.excluded_bad_loop
#print axioms JsProof.Test262.JSONRaw.Boundary.excluded_template

end JsProof.Test262.JSONRaw.Boundary
