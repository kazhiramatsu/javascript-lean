import Test262StringBoundSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundSplit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringBoundSplit.lexAll s | return false
  return (StringBoundSplit.parse ts).isSome

theorem excluded_shadow : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var lim=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var f=String.prototype.split.bind(0); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),other); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_wrong_eval : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(run('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('h()'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return
2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_dangling : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}f();"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Object); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl
theorem excluded_typeof : admitted r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 2;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"o"'),lim); assert.sameValue(typeof f,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,2); assert.sameValue(a[1].substring(0,2),'bj');}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_method
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_wrong_eval
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_side_effect
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_dangling
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_ctor
#print axioms JsProof.Test262.StringBoundSplit.Boundary.excluded_typeof

end JsProof.Test262.StringBoundSplit.Boundary
