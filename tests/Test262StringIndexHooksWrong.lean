import Test262StringIndexHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIndexHooks.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringIndexHooks.lexAll s | none
  let c ← StringIndexHooks.parse ts
  return StringIndexHooks.check c

theorem wrong_index : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({toString:function(){return 'am';},valueOf:trap}),0,'answer');"# = some false := by kernel_rfl
theorem wrong_error : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.throws(TypeError,function(){'panama'.indexOf('m',{toString:function(){throw new Stop();}});},'fault');"# = some false := by kernel_rfl
theorem not_native : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.throws(Stop,function(){'panama'.indexOf({[Symbol.toPrimitive]:function(){return {};},toString:trap});},'fault');"# = some false := by kernel_rfl
theorem no_retry : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf('a',{[Symbol.toPrimitive]:undefined,valueOf:function(){return Object(2);},toString:function(){return 4;}}),1,'answer');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringIndexHooks.Wrong.wrong_index
#print axioms JsProof.Test262.StringIndexHooks.Wrong.wrong_error
#print axioms JsProof.Test262.StringIndexHooks.Wrong.not_native
#print axioms JsProof.Test262.StringIndexHooks.Wrong.no_retry

end JsProof.Test262.StringIndexHooks.Wrong
