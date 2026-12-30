import Test262StringSplitTagged
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitTagged.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitTagged.lexAll s | return false
  return (StringSplitTagged.parse ts).isSome

theorem excluded_aliased : admitted r#"var obj = {toString:function(){return 'pundefined-q';}}; obj.split = String.prototype.split; var obj = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0].substring(3,0),'pun');"# = false := by kernel_rfl
theorem excluded_other_call : admitted r#"var obj = Math; obj.split = String.prototype.split; var res = other.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Math]');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var obj = Math; obj.split = String.prototype.split; var Array = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Math]');"# = false := by kernel_rfl
theorem excluded_break_return : admitted r#"var obj = {toString:function(){return
'pundefined-q';}}; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0].substring(3,0),'pun');"# = false := by kernel_rfl
theorem excluded_unexpected : admitted r#"var obj = Math; obj.split = String.prototype.split; var res = obj.split(0); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Math]');"# = false := by kernel_rfl
theorem excluded_slice : admitted r#"var obj = {toString:function(){return 'pundefined-q';}}; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0].slice(3,0),'pun');"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var obj = Math; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(obj.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Math]');"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var obj = Math; obj.split = String.prototype.split; var res = obj.split(); assert.sameValue(res.constructor,Array); assert.sameValue(res.length,1); assert.sameValue(res[0],'[object Math]'); emit();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_aliased
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_other_call
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_break_return
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_unexpected
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_slice
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_foreign
#print axioms JsProof.Test262.StringSplitTagged.Boundary.excluded_tail

end JsProof.Test262.StringSplitTagged.Boundary
