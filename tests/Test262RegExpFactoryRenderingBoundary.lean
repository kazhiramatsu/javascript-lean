import Test262RegExpFactoryRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFactoryRendering.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFactoryRendering.lexAll s | return false
  return (RegExpFactoryRendering.parse ts).isSome

theorem excluded_returned_line : admitted r#"var __instance=RegExp({toString:function(){return
'[e-z]*';}},'mg');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'[e-z]*','msg');"# = false := by kernel_rfl
theorem excluded_different_object : admitted r#"var __re='k+';var __instance=RegExp(__re,'ig');assert.sameValue(__re.constructor,RegExp,'msg');assert.sameValue(__instance.source,__re,'msg');"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var __instance=RegExp({valueOf:function(){return '[e-z]*';}},'mg');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'[e-z]*','msg');"# = false := by kernel_rfl
theorem excluded_wrong_order : admitted r#"var __re=new RegExp(null,void 0);assert.sameValue(__re.source,'null','msg');assert.sameValue(__re.ignoreCase,false,'msg');assert.sameValue(__re.global,false,'msg');assert.sameValue(__re.ignoreCase,false,'msg');"# = false := by kernel_rfl
theorem excluded_nonnull : admitted r#"var __re=new RegExp(false,void 0);assert.sameValue(__re.source,'null','msg');assert.sameValue(__re.multiline,false,'msg');assert.sameValue(__re.global,false,'msg');assert.sameValue(__re.ignoreCase,false,'msg');"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"var RegExp=RegExp({toString:function(){return '[e-z]*';}},'mg');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'[e-z]*','msg');"# = false := by kernel_rfl
theorem excluded_postscript : admitted r#"var __re='k+';var __instance=RegExp(__re,'ig');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,__re,'msg');__re=0;"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var __instance=RegExp({toString:function(){return x(),'[e-z]*';}},'mg');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'[e-z]*','msg');"# = false := by kernel_rfl
theorem excluded_saved_literal : admitted r#"var __re='k+';var __instance=RegExp(__re,'ig');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,'k+','msg');"# = false := by kernel_rfl
theorem excluded_unicode : admitted r#"var __re='k+';var __instance=RegExp(__re,'ugi');assert.sameValue(__instance.constructor,RegExp,'msg');assert.sameValue(__instance.source,__re,'msg');"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_returned_line
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_different_object
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_wrong_order
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_nonnull
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_postscript
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_side_effect
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_saved_literal
#print axioms JsProof.Test262.RegExpFactoryRendering.Boundary.excluded_unicode

end JsProof.Test262.RegExpFactoryRendering.Boundary
