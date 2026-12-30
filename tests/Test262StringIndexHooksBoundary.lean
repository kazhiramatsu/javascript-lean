import Test262StringIndexHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIndexHooks.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringIndexHooks.lexAll s | return false
  return (StringIndexHooks.parse ts).isSome

theorem excluded_duplicate : admitted r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({toString:function(){return 'am';},toString:trap}),3,'answer');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function trap(){throw new Test262Error();}function Symbol(){}assert.sameValue('panama'.indexOf({toString:function(){return 'am';},valueOf:trap}),3,'answer');"# = false := by kernel_rfl
theorem excluded_captured : admitted r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({toString:function(){return data;},valueOf:trap}),3,'answer');"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({toString:function(){return
'am';},valueOf:trap}),3,'answer');"# = false := by kernel_rfl
theorem excluded_different : admitted r#"function trap(){throw new Test262Error();}function Stop(){}assert.throws(Stop,function(){'panama'.indexOf('m',{toString:function(){throw new Other();}});},'fault');"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({[Symbol.match]:function(){return 'na';},toString:trap,valueOf:trap}),2,'answer');"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({toString:function(){return 'am';},valueOf:trap}),3,'answer');void 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_captured
#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_different
#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_computed
#print axioms JsProof.Test262.StringIndexHooks.Boundary.excluded_trailing

end JsProof.Test262.StringIndexHooks.Boundary
