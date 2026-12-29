import Test262JSONBigInt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONBigInt.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONBigInt.lexAll s | none
  let c ← JSONBigInt.parse ts
  return JSONBigInt.check c

theorem primitive_wrong : checked r#"Object.defineProperty(BigInt.prototype,'toJSON',{get(){'use strict';return ()=>typeof this;}});assert.sameValue(JSON.stringify(-9n),'"object"');"# = some false := by kernel_rfl
theorem box_wrong : checked r#"Object.defineProperty(BigInt.prototype,'toJSON',{get(){'use strict';return ()=>typeof this;}});assert.sameValue(JSON.stringify(Object(14n)),'"bigint"');"# = some false := by kernel_rfl
theorem no_throw : checked r#"BigInt.prototype.toJSON=function(){return this.toString();};assert.throws(TypeError,()=>JSON.stringify(22n));"# = some false := by kernel_rfl
theorem late_step : checked r#"let n;function redo(result,label,val){assert.sameValue(n++,1);assert.sameValue(val,9n);return result;}BigInt.prototype.toJSON=function(){assert.sameValue(n++,0);return 9n;};n=0;assert.throws(TypeError,()=>JSON.stringify(-8n,(k,w)=>redo(Object(-5n),k,w)));assert.sameValue(n,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONBigInt.Wrong.primitive_wrong
#print axioms JsProof.Test262.JSONBigInt.Wrong.box_wrong
#print axioms JsProof.Test262.JSONBigInt.Wrong.no_throw
#print axioms JsProof.Test262.JSONBigInt.Wrong.late_step

end JsProof.Test262.JSONBigInt.Wrong
