import Test262JSONCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONCoercion.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONCoercion.lexAll s | none
  let c ← JSONCoercion.parse ts
  return JSONCoercion.check c

theorem wrong_first : checked r#"assert.sameValue(JSON.parse({toString:function(){return 'false';},valueOf:function(){return 'true';}}),true);"# = some false := by kernel_rfl
theorem missing_call : checked r#"assert.throws(Test262Error,function(){JSON.parse({toString:function(){return '[]';}});});"# = some false := by kernel_rfl
theorem wrong_error : checked r#"assert.throws(TypeError,function(){JSON.parse({toString:function(){throw new Test262Error();}});});"# = some false := by kernel_rfl
theorem mistaken_syntax : checked r#"assert.throws(SyntaxError,function(){JSON.parse({toString:null,valueOf:null});});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONCoercion.Wrong.wrong_first
#print axioms JsProof.Test262.JSONCoercion.Wrong.missing_call
#print axioms JsProof.Test262.JSONCoercion.Wrong.wrong_error
#print axioms JsProof.Test262.JSONCoercion.Wrong.mistaken_syntax

end JsProof.Test262.JSONCoercion.Wrong
