import Test262JSONDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONDirect.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONDirect.lexAll s | return false
  return (JSONDirect.parse ts).isSome

theorem excluded_reviver : admitted r#"JSON.parse('1',function(k,x){return x;});"# = false := by kernel_rfl
theorem excluded_intercept : admitted r#"JSON.parse = function() {return true;}; JSON.parse('1');"# = false := by kernel_rfl
theorem excluded_coercion_hook : admitted r#"JSON.parse({toString(){return '1';}});"# = false := by kernel_rfl
theorem excluded_unused_body : admitted r#"assert.throws(SyntaxError, function(){JSON.parse('1');throw new SyntaxError();});"# = false := by kernel_rfl
theorem excluded_global_symbol : admitted r#"var JSON=Symbol('x');JSON.parse('1');"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"JSON.parse('1'); foo();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONDirect.Boundary.excluded_reviver
#print axioms JsProof.Test262.JSONDirect.Boundary.excluded_intercept
#print axioms JsProof.Test262.JSONDirect.Boundary.excluded_coercion_hook
#print axioms JsProof.Test262.JSONDirect.Boundary.excluded_unused_body
#print axioms JsProof.Test262.JSONDirect.Boundary.excluded_global_symbol
#print axioms JsProof.Test262.JSONDirect.Boundary.excluded_tail

end JsProof.Test262.JSONDirect.Boundary
