import Test262FunctionBuiltinLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBuiltinLength.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBuiltinLength.lexAll s | none
  let c ← FunctionBuiltinLength.parse ts
  return FunctionBuiltinLength.check c

theorem undeleted : checked r#"for(var fun of [Math.sin]){assert.sameValue(delete fun.length,false);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = some false := by kernel_rfl
theorem own : checked r#"for(var fun of [Math.sin]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),true);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = some false := by kernel_rfl
theorem absent : checked r#"for(var fun of [eval]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,false);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = some false := by kernel_rfl
theorem silent : checked r#"for(var fun of [Array.prototype.map]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,Math.hypot);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,Math.hypot);}"# = some false := by kernel_rfl
theorem defined : checked r#"for(var fun of [Math.sin]){assert.sameValue(delete fun.length,true);assert.sameValue(fun.hasOwnProperty('length'),false);assert.sameValue('length' in fun,true);assert.sameValue(fun.length,0);fun.length=Math.hypot;assert.sameValue(fun.length,0);Object.defineProperty(fun,'length',{value:Math.hypot});assert.sameValue(fun.length,0);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBuiltinLength.Wrong.undeleted
#print axioms JsProof.Test262.FunctionBuiltinLength.Wrong.own
#print axioms JsProof.Test262.FunctionBuiltinLength.Wrong.absent
#print axioms JsProof.Test262.FunctionBuiltinLength.Wrong.silent
#print axioms JsProof.Test262.FunctionBuiltinLength.Wrong.defined

end JsProof.Test262.FunctionBuiltinLength.Wrong
