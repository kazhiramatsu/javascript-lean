import Test262JSONNonHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONNonHook.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONNonHook.lexAll s | return false
  return (JSONNonHook.parse ts).isSome

theorem excluded_flags : admitted r#"assert.sameValue(JSON.stringify({toJSON:/b/g}),'{}');"# = false := by kernel_rfl
theorem excluded_whitespace : admitted r#"assert.sameValue(JSON.stringify({toJSON:/ a /}),'{}');"# = false := by kernel_rfl
theorem excluded_line : admitted r#"assert.sameValue(JSON.stringify({toJSON:/a
b/}),'{}');"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"assert.sameValue(JSON.stringify({['toJSON']:/abc/}),'{"toJSON":{}}');"# = false := by kernel_rfl
theorem excluded_callable : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){}}),'{}');"# = false := by kernel_rfl
theorem excluded_other : admitted r#"assert.sameValue(JSON.stringify({name:/xx/}),'{}');"# = false := by kernel_rfl
theorem excluded_operation : admitted r#"assert.sameValue(JSON.stringify({toJSON:a/b/c}),'{}');"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"assert.sameValue(JSON.stringify({toJSON:/\w/}),'{}');"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"assert.sameValue(JSON.stringify({toJSON:/abc/}),'{"toJSON":{}}');extra();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_flags
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_whitespace
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_line
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_computed
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_callable
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_other
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_operation
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_escaped
#print axioms JsProof.Test262.JSONNonHook.Boundary.excluded_tail

end JsProof.Test262.JSONNonHook.Boundary
