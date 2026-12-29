import Test262JSONBigIntRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONBigIntRealm.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONBigIntRealm.lexAll s | none
  let c ← JSONBigIntRealm.parse ts
  return JSONBigIntRealm.check c

theorem separate : checked r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));BigInt.prototype.toJSON=function(){return this.toString();};assert.throws(TypeError,()=>JSON.stringify(a));R.BigInt.prototype.toJSON=function(){return this.toString();};assert.sameValue(JSON.stringify(a),'"27"');"# = some true := by kernel_rfl
theorem local_primitive : checked r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));R.BigInt.prototype.toJSON=function(){return this.toString();};assert.throws(TypeError,()=>JSON.stringify(R.BigInt(27)));"# = some true := by kernel_rfl
theorem wrapped_arrow : checked r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));Object.defineProperty(R.BigInt.prototype,'toJSON',{get(){'use strict';return ()=>typeof this;}});assert.sameValue(JSON.stringify(a),'"object"');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONBigIntRealm.Ordinary.separate
#print axioms JsProof.Test262.JSONBigIntRealm.Ordinary.local_primitive
#print axioms JsProof.Test262.JSONBigIntRealm.Ordinary.wrapped_arrow

end JsProof.Test262.JSONBigIntRealm.Ordinary
