import Test262StringBoundSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundSplit.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringBoundSplit.lexAll s | none
  let c ← StringBoundSplit.parse ts
  return StringBoundSplit.check c

theorem separator_lower : checked r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = some true := by kernel_rfl
theorem single_limit : checked r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 1;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"b"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,1); assert.sameValue(a[0].substring(2,0),'[o');}"# = some true := by kernel_rfl
theorem front : checked r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 3;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"["'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[0].substring(0,2),'');}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringBoundSplit.Ordinary.separator_lower
#print axioms JsProof.Test262.StringBoundSplit.Ordinary.single_limit
#print axioms JsProof.Test262.StringBoundSplit.Ordinary.front

end JsProof.Test262.StringBoundSplit.Ordinary
