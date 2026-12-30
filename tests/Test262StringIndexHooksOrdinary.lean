import Test262StringIndexHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIndexHooks.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringIndexHooks.lexAll s | none
  let c ← StringIndexHooks.parse ts
  return StringIndexHooks.check c

theorem string_preference : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({toString:function(){return 'am';},valueOf:trap}),3,'answer');"# = some true := by kernel_rfl
theorem wrapper_retry : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf('a',{[Symbol.toPrimitive]:undefined,valueOf:function(){return Object(2);},toString:function(){return 4;}}),5,'answer');"# = some true := by kernel_rfl
theorem exotic_object : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.throws(TypeError,function(){'panama'.indexOf({[Symbol.toPrimitive]:function(){return {};},toString:trap});},'fault');"# = some true := by kernel_rfl
theorem custom_exception : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.throws(Stop,function(){'panama'.indexOf('m',{toString:function(){throw new Stop();}});},'fault');"# = some true := by kernel_rfl
theorem symbol_first : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.sameValue('panama'.indexOf({[Symbol.toPrimitive]:function(){return 'na';},toString:trap,valueOf:trap}),2,'answer');"# = some true := by kernel_rfl
theorem skipped : checked r#"function trap(){throw new Test262Error();}function Stop(){}assert.throws(TypeError,function(){'panama'.indexOf({toString:{},valueOf:null});},'fault');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringIndexHooks.Ordinary.string_preference
#print axioms JsProof.Test262.StringIndexHooks.Ordinary.wrapper_retry
#print axioms JsProof.Test262.StringIndexHooks.Ordinary.exotic_object
#print axioms JsProof.Test262.StringIndexHooks.Ordinary.custom_exception
#print axioms JsProof.Test262.StringIndexHooks.Ordinary.symbol_first
#print axioms JsProof.Test262.StringIndexHooks.Ordinary.skipped

end JsProof.Test262.StringIndexHooks.Ordinary
