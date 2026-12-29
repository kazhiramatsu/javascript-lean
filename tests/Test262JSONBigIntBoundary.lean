import Test262JSONBigInt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONBigInt.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONBigInt.lexAll s | return false
  return (JSONBigInt.parse ts).isSome

theorem excluded_escaped : admitted r#"Object.defineProperty(BigInt.prototype,'toJSON',{get(){'use\x20strict';return ()=>typeof this;}});assert.sameValue(JSON.stringify(-9n),'"bigint"');assert.sameValue(JSON.stringify(Object(-9n)),'"object"');"# = false := by kernel_rfl
theorem excluded_unmarked : admitted r#"Object.defineProperty(BigInt.prototype,'toJSON',{get(){return ()=>typeof this;}});assert.sameValue(JSON.stringify(-9n),'"bigint"');assert.sameValue(JSON.stringify(Object(-9n)),'"object"');"# = false := by kernel_rfl
theorem excluded_cross : admitted r#"var r=$262.createRealm().global;var x=r.Object(23n);assert.throws(TypeError,()=>JSON.stringify(x));"# = false := by kernel_rfl
theorem excluded_dispatch_names : admitted r#"let n;function redo(result,label,val){assert.sameValue(n++,1);assert.sameValue(val,9n);return result;}BigInt.prototype.toJSON=function(){assert.sameValue(n++,0);return 9n;};n=0;assert.throws(TypeError,()=>JSON.stringify(-8n,(k,w)=>redo(Object(-5n),w,k)));assert.sameValue(n,2);"# = false := by kernel_rfl
theorem excluded_bad_arrow : admitted r#"let n;function redo(result,label,val){assert.sameValue(n++,1);assert.sameValue(val,9n);return result;}BigInt.prototype.toJSON=function(){assert.sameValue(n++,0);return 9n;};n=0;assert.throws(TypeError,()=>JSON.stringify(-8n,(k,w)
=>redo(Object(-5n),k,w)));assert.sameValue(n,2);"# = false := by kernel_rfl
theorem excluded_bad_step : admitted r#"let n;function redo(result,label,val){assert.sameValue(n
++,1);assert.sameValue(val,9n);return result;}BigInt.prototype.toJSON=function(){assert.sameValue(n++,0);return 9n;};n=0;assert.throws(TypeError,()=>JSON.stringify(-8n,(k,w)=>redo(Object(-5n),k,w)));assert.sameValue(n,2);"# = false := by kernel_rfl
theorem excluded_rename : admitted r#"var BigInt=Object(-11n);assert.throws(TypeError,()=>JSON.stringify(BigInt));"# = false := by kernel_rfl
theorem excluded_only_hook : admitted r#"Object.defineProperty(BigInt.prototype,'toJSON',{get(){'use strict';return ()=>typeof this;}});"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_escaped
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_unmarked
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_cross
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_dispatch_names
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_bad_arrow
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_bad_step
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_rename
#print axioms JsProof.Test262.JSONBigInt.Boundary.excluded_only_hook

end JsProof.Test262.JSONBigInt.Boundary
