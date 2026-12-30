import Test262StringBoundSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundSplit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringBoundSplit.lexAll s | none
  let c ← StringBoundSplit.parse ts
  return StringBoundSplit.check c

theorem wrong_type : checked r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'string'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = some false := by kernel_rfl
theorem wrong_length : checked r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 1;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"e"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[0].substring(0,1),'[');}"# = some false := by kernel_rfl
theorem wrong_span : checked r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"b"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(1,4),'xxx');}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringBoundSplit.Wrong.wrong_type
#print axioms JsProof.Test262.StringBoundSplit.Wrong.wrong_length
#print axioms JsProof.Test262.StringBoundSplit.Wrong.wrong_span

end JsProof.Test262.StringBoundSplit.Wrong
