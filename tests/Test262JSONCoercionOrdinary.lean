import Test262JSONCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONCoercion.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONCoercion.lexAll s | none
  let c ← JSONCoercion.parse ts
  return JSONCoercion.check c

theorem prefer_string : checked r#"var converted = JSON.parse({valueOf: function(){throw new Test262Error();}, toString: function(){return '42';},});assert.sameValue(converted,42);"# = some true := by kernel_rfl
theorem getter_abrupt : checked r#"assert.throws(Test262Error,function(){ JSON.parse({toString:null,get valueOf(){throw new Test262Error('getter');}}); });"# = some true := by kernel_rfl
theorem numeric_default : checked r#"assert.sameValue(JSON.parse({toString: null, valueOf:function(){return 3;}}),3);"# = some true := by kernel_rfl
theorem exotic_precedence : checked r#"assert.sameValue(JSON.parse({[Symbol.toPrimitive]:function(){return 'true';},toString:function(){throw new Test262Error();}}),true);"# = some true := by kernel_rfl
theorem no_candidate : checked r#"assert.throws(TypeError,function(){JSON.parse({toString:null,valueOf:null});});"# = some true := by kernel_rfl
theorem malformed_return : checked r#"assert.throws(SyntaxError,function(){JSON.parse({toString:function(){return ']';}});});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONCoercion.Ordinary.prefer_string
#print axioms JsProof.Test262.JSONCoercion.Ordinary.getter_abrupt
#print axioms JsProof.Test262.JSONCoercion.Ordinary.numeric_default
#print axioms JsProof.Test262.JSONCoercion.Ordinary.exotic_precedence
#print axioms JsProof.Test262.JSONCoercion.Ordinary.no_candidate
#print axioms JsProof.Test262.JSONCoercion.Ordinary.malformed_return

end JsProof.Test262.JSONCoercion.Ordinary
