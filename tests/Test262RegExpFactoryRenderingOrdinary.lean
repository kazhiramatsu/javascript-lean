import Test262RegExpFactoryRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFactoryRendering.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFactoryRendering.lexAll s | none
  let c ← RegExpFactoryRendering.parse ts
  return RegExpFactoryRendering.check c

theorem saved_text : checked r#"var __re='k+';var __instance=RegExp(__re,'ig');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,__re,'msg');"# = some true := by kernel_rfl
theorem custom : checked r#"var __instance=RegExp({toString:function(){return '[e-z]*';}},'mg');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'[e-z]*','msg');"# = some true := by kernel_rfl
theorem plain : checked r#"var __re=new RegExp(null,void 0);assert.sameValue(__re.source,'null','msg');assert.sameValue(__re.multiline,false,'msg');assert.sameValue(__re.global,false,'msg');assert.sameValue(__re.ignoreCase,false,'msg');"# = some true := by kernel_rfl
theorem saved_class : checked r#"var __re='[g-q]*';var __instance=RegExp(__re,'');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,__re,'msg');"# = some true := by kernel_rfl
theorem converted_plus : checked r#"var __instance=RegExp({toString:function(){return 'm+';}},'i');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'m+','msg');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFactoryRendering.Ordinary.saved_text
#print axioms JsProof.Test262.RegExpFactoryRendering.Ordinary.custom
#print axioms JsProof.Test262.RegExpFactoryRendering.Ordinary.plain
#print axioms JsProof.Test262.RegExpFactoryRendering.Ordinary.saved_class
#print axioms JsProof.Test262.RegExpFactoryRendering.Ordinary.converted_plus

end JsProof.Test262.RegExpFactoryRendering.Ordinary
