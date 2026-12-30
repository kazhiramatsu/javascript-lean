import Test262StringSplitTagged
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitTagged.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitTagged.lexAll s | none
  let c ← StringSplitTagged.parse ts
  return StringSplitTagged.check c

theorem tag_via_math : checked r#"var obj = Math; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Math]');"# = some true := by kernel_rfl
theorem swapped_span : checked r#"var obj = {toString:function(){return 'pundefined-q';}}; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0].substring(3,0),'pun');"# = some true := by kernel_rfl
theorem no_search : checked r#"var obj = {toString:function(){return 'pundefined-q';}}; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'pundefined-q');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSplitTagged.Ordinary.tag_via_math
#print axioms JsProof.Test262.StringSplitTagged.Ordinary.swapped_span
#print axioms JsProof.Test262.StringSplitTagged.Ordinary.no_search

end JsProof.Test262.StringSplitTagged.Ordinary
