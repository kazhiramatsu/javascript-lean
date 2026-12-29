import Test262JSONStringify
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringify.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONStringify.lexAll s | return false
  return (JSONStringify.parse ts).isSome

theorem excluded_getter : admitted r#"assert.sameValue(JSON.stringify({get x(){return 1;}}),'{}');"# = false := by kernel_rfl
theorem excluded_no_assert : admitted r#"var a=Symbol();"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"assert.sameValue(JSON.stringify({__proto__:null}),'{}');"# = false := by kernel_rfl
theorem excluded_redeclaration : admitted r#"var a=1;var a=2;assert.sameValue(JSON.stringify(a),'2');"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){return [];}}),'[]');"# = false := by kernel_rfl
theorem excluded_mutator : admitted r#"var a={};a.__proto__=null;assert.sameValue(JSON.stringify(a),'{}');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var JSON={};assert.sameValue(JSON.stringify(1),'1');"# = false := by kernel_rfl
theorem excluded_operator_label : admitted r#"assert.sameValue(JSON.stringify({<:1}),'{"<":1}');"# = false := by kernel_rfl
theorem excluded_division_label : admitted r#"assert.sameValue(JSON.stringify({/:3}),'{"/":3}');"# = false := by kernel_rfl
theorem excluded_operator_store : admitted r#"var t={};t.> =3;assert.sameValue(JSON.stringify(t),'{">":3}');"# = false := by kernel_rfl
theorem allows_keyword : admitted r#"assert.sameValue(JSON.stringify({default:1,"/":2}), '{"default":1,"/":2}');"# = true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_getter
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_no_assert
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_proto
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_redeclaration
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_callback
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_mutator
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_operator_label
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_division_label
#print axioms JsProof.Test262.JSONStringify.Boundary.excluded_operator_store
#print axioms JsProof.Test262.JSONStringify.Boundary.allows_keyword

end JsProof.Test262.JSONStringify.Boundary
