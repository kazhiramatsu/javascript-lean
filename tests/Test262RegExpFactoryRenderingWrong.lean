import Test262RegExpFactoryRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFactoryRendering.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFactoryRendering.lexAll s | none
  let c ← RegExpFactoryRendering.parse ts
  return RegExpFactoryRendering.check c

theorem wrong_bit : checked r#"var __re=new RegExp(null,void 0);assert.sameValue(__re.source,'null','msg');assert.sameValue(__re.multiline,false,'msg');assert.sameValue(__re.global,true,'msg');assert.sameValue(__re.ignoreCase,false,'msg');"# = some false := by kernel_rfl
theorem wrong_source : checked r#"var __re=new RegExp(null,void 0);assert.sameValue(__re.source,'undefined','msg');assert.sameValue(__re.multiline,false,'msg');assert.sameValue(__re.global,false,'msg');assert.sameValue(__re.ignoreCase,false,'msg');"# = some false := by kernel_rfl
theorem conversion : checked r#"var __instance=RegExp({toString:function(){return '[e-q]*';}},'mg');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'[e-z]*','msg');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFactoryRendering.Wrong.wrong_bit
#print axioms JsProof.Test262.RegExpFactoryRendering.Wrong.wrong_source
#print axioms JsProof.Test262.RegExpFactoryRendering.Wrong.conversion

end JsProof.Test262.RegExpFactoryRendering.Wrong
