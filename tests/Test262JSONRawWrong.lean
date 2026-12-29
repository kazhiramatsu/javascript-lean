import Test262JSONRaw
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRaw.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRaw.lexAll s | none
  let c ← JSONRaw.parse ts
  return JSONRaw.check c

theorem quoted_blank : checked r#"assert.throws(SyntaxError,()=>{JSON.rawJSON('" "');});"# = some false := by kernel_rfl
theorem bad_class : checked r#"assert.throws(TypeError,()=>{JSON.rawJSON(undefined);});"# = some false := by kernel_rfl
theorem valid_decimal : checked r#"assert.throws(SyntaxError,()=>{JSON.rawJSON('1e+2');});"# = some false := by kernel_rfl
theorem symbol_wrong : checked r#"assert.throws(SyntaxError,()=>{JSON.rawJSON(Symbol('key'));});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONRaw.Wrong.quoted_blank
#print axioms JsProof.Test262.JSONRaw.Wrong.bad_class
#print axioms JsProof.Test262.JSONRaw.Wrong.valid_decimal
#print axioms JsProof.Test262.JSONRaw.Wrong.symbol_wrong

end JsProof.Test262.JSONRaw.Wrong
