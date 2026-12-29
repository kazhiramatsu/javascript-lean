import Test262JSONMember
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONMember.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONMember.lexAll s | return false
  return (JSONMember.parse ts).isSome

theorem excluded_shadow : admitted r#"var Object=JSON.parse('{}');assert.sameValue(Object.getPrototypeOf(Object),Object.prototype);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var a=JSON.parse('{"z":1}');assert.sameValue(b.z,1);"# = false := by kernel_rfl
theorem excluded_reviver : admitted r#"var a=JSON.parse('[]',function(k,v){return v;});assert.sameValue(a.length,0);"# = false := by kernel_rfl
theorem excluded_unused : admitted r#"var a=JSON.parse('{}');"# = false := by kernel_rfl
theorem excluded_unobserved_effect : admitted r#"var a=JSON.parse('{}');a.name=1;assert.sameValue(a.name,1);"# = false := by kernel_rfl
theorem excluded_root_assignment : admitted r#"var a=JSON.parse('{}');assert.sameValue(a.__proto__=null,null);"# = false := by kernel_rfl
theorem excluded_operator_field : admitted r#"var t=JSON.parse('{"<":2}');assert.sameValue(t.<,2);"# = false := by kernel_rfl
theorem allows_keyword : admitted r#"var obj=JSON.parse('{"default":1,"<":2}');assert.sameValue(obj.default,1);assert.sameValue(obj["<"],2);"# = true := by kernel_rfl

#print axioms JsProof.Test262.JSONMember.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONMember.Boundary.excluded_other
#print axioms JsProof.Test262.JSONMember.Boundary.excluded_reviver
#print axioms JsProof.Test262.JSONMember.Boundary.excluded_unused
#print axioms JsProof.Test262.JSONMember.Boundary.excluded_unobserved_effect
#print axioms JsProof.Test262.JSONMember.Boundary.excluded_root_assignment
#print axioms JsProof.Test262.JSONMember.Boundary.excluded_operator_field
#print axioms JsProof.Test262.JSONMember.Boundary.allows_keyword

end JsProof.Test262.JSONMember.Boundary
