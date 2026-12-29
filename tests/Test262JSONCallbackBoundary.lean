import Test262JSONCallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONCallback.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONCallback.lexAll s | return false
  return (JSONCallback.parse ts).isSome

theorem excluded_operator : admitted r#"var x={get /(){return 4;}};assert.sameValue(JSON.stringify(x),'{}');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var base=3;var fn=function(key,base){return base;};assert.sameValue(JSON.stringify(7,fn),'3');"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var x={get item(){return
7;}};assert.sameValue(JSON.stringify(x),'{"item":7}');"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var x={set a(v){}};assert.sameValue(JSON.stringify(x),'{}');"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var g=function(){return work();};assert.sameValue(JSON.stringify(4,g),'3');"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var x={};var x=2;assert.sameValue(JSON.stringify(x),'2');"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(JSON.stringify(null),'null');JSON.stringify(1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_operator
#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_newline
#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_setter
#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_dynamic
#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_duplicate
#print axioms JsProof.Test262.JSONCallback.Boundary.excluded_trailing

end JsProof.Test262.JSONCallback.Boundary
