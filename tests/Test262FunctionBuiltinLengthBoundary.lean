import Test262FunctionBuiltinLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBuiltinLength.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionBuiltinLength.lexAll s | return false
  return (FunctionBuiltinLength.parse ts).isSome

theorem excluded_strict : admitted r#"'use strict';for(var fun of [Math.sin]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Math = {};for(var fun of [Math.sin]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_call : admitted r#"for(var fun of [eval('42')]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"for(var fun of [,eval]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"for(var fun of [Math['sin']]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_new_key : admitted r#"for(var fun of [Math.sin]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{get:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_other : admitted r#"for(var fun of [Math.sin]){assert.sameValue(delete Array.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"for(var fun of [Math.sin]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}var more;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_strict
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_call
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_hole
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_computed
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_new_key
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_other
#print axioms JsProof.Test262.FunctionBuiltinLength.Boundary.excluded_tail

end JsProof.Test262.FunctionBuiltinLength.Boundary
