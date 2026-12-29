import Test262JSONBigInt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONBigInt.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONBigInt.lexAll s | none
  let c ← JSONBigInt.parse ts
  return JSONBigInt.check c

theorem dual_receiver : checked r#"Object.defineProperty(BigInt.prototype,'toJSON',{get(){'use strict';return ()=>typeof this;}});assert.sameValue(JSON.stringify(-9n),'"bigint"');assert.sameValue(JSON.stringify(Object(-9n)),'"object"');"# = some true := by kernel_rfl
theorem step_order : checked r#"let n;function redo(result,label,val){assert.sameValue(n++,1);assert.sameValue(val,9n);return result;}BigInt.prototype.toJSON=function(){assert.sameValue(n++,0);return 9n;};n=0;assert.throws(TypeError,()=>JSON.stringify(-8n,(k,w)=>redo(Object(-5n),k,w)));assert.sameValue(n,2);"# = some true := by kernel_rfl
theorem native_unboxed : checked r#"var item=-33n;assert.throws(TypeError,()=>JSON.stringify(item));BigInt.prototype.toJSON=function(){return this.toString();};assert.sameValue(JSON.stringify(item),'"-33"');"# = some true := by kernel_rfl
theorem wrapped_value : checked r#"BigInt.prototype.toJSON=function(){return this.toString();};assert.sameValue(JSON.stringify(Object(BigInt(71))),'"71"');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONBigInt.Ordinary.dual_receiver
#print axioms JsProof.Test262.JSONBigInt.Ordinary.step_order
#print axioms JsProof.Test262.JSONBigInt.Ordinary.native_unboxed
#print axioms JsProof.Test262.JSONBigInt.Ordinary.wrapped_value

end JsProof.Test262.JSONBigInt.Ordinary
