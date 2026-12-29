import Test262JSONCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONCoercion.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONCoercion.lexAll s | return false
  return (JSONCoercion.parse ts).isSome

theorem excluded_return_line : admitted r#"assert.sameValue(JSON.parse({toString:function(){return
'42';}}),42);"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"assert.throws(Test262Error,function(){JSON.parse({toString:function(){throw/*
*/new Test262Error();}});});"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"assert.sameValue(JSON.parse({toString:function(){return previous;}}),1);"# = false := by kernel_rfl
theorem excluded_bad_binding : admitted r#"var JSON=JSON.parse({toString:function(){return '1';}});assert.sameValue(JSON,1);"# = false := by kernel_rfl
theorem excluded_unrelated_get : admitted r#"assert.sameValue(JSON.parse({get extra(){return 1;}}),1);"# = false := by kernel_rfl
theorem excluded_effects : admitted r#"assert.sameValue(JSON.parse({toString:function(){count++;return 'true';}}),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONCoercion.Boundary.excluded_return_line
#print axioms JsProof.Test262.JSONCoercion.Boundary.excluded_throw_line
#print axioms JsProof.Test262.JSONCoercion.Boundary.excluded_outside
#print axioms JsProof.Test262.JSONCoercion.Boundary.excluded_bad_binding
#print axioms JsProof.Test262.JSONCoercion.Boundary.excluded_unrelated_get
#print axioms JsProof.Test262.JSONCoercion.Boundary.excluded_effects

end JsProof.Test262.JSONCoercion.Boundary
