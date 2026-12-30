import Test262StringSplitTagged
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitTagged.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitTagged.lexAll s | none
  let c ← StringSplitTagged.parse ts
  return StringSplitTagged.check c

theorem wrong_tag : checked r#"var obj = Math; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Object]');"# = some false := by kernel_rfl
theorem wrong_length : checked r#"var obj = {toString:function(){return 'pundefined-q';}}; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,2); assert.sameValue(res[0],'pundefined-q');"# = some false := by kernel_rfl
theorem wrong_span : checked r#"var obj = Math; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0].substring(0,1),'o');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitTagged.Wrong.wrong_tag
#print axioms JsProof.Test262.StringSplitTagged.Wrong.wrong_length
#print axioms JsProof.Test262.StringSplitTagged.Wrong.wrong_span

end JsProof.Test262.StringSplitTagged.Wrong
