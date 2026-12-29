import Test262JSONNamespace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONNamespace.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONNamespace.lexAll s | return false
  return (JSONNamespace.parse ts).isSome

theorem excluded_shadowed : admitted r#"var lib=JSON;assert.throws(TypeError,function(){var lib=lib();});"# = false := by kernel_rfl
theorem excluded_intrinsic : admitted r#"var lib=JSON;assert.throws(TypeError,function(){var JSON=JSON();});"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var lib=JSON;assert.throws(TypeError,function(){new Math();});"# = false := by kernel_rfl
theorem excluded_nonempty : admitted r#"var lib=JSON;assert.throws(TypeError,function(){lib(1);});"# = false := by kernel_rfl
theorem excluded_corrupt : admitted r#"var lib=JSON;assert.throws(TypeError,function(){lib();extra();});"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var lib=JSON;var count=0;for(var name in other){count++;}assert.sameValue(count,0);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var lib=JSON;var count=0;for(var lib in JSON){count++;}assert.sameValue(count,0);"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"var lib=JSON;var count=0;for(var name in JSON){count
++;}assert.sameValue(count,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_shadowed
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_intrinsic
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_other
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_nonempty
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_corrupt
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_target
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_alias
#print axioms JsProof.Test262.JSONNamespace.Boundary.excluded_postfix

end JsProof.Test262.JSONNamespace.Boundary
