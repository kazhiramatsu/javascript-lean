import Test262JSONBigIntRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONBigIntRealm.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONBigIntRealm.lexAll s | none
  let c ← JSONBigIntRealm.parse ts
  return JSONBigIntRealm.check c

theorem wrong_realm : checked r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));R.BigInt.prototype.toJSON=function(){return this.toString();};assert.throws(TypeError,()=>JSON.stringify(a));"# = some false := by kernel_rfl
theorem wrong_text : checked r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));R.BigInt.prototype.toJSON=function(){return this.toString();};assert.sameValue(JSON.stringify(a),'"72"');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONBigIntRealm.Wrong.wrong_realm
#print axioms JsProof.Test262.JSONBigIntRealm.Wrong.wrong_text

end JsProof.Test262.JSONBigIntRealm.Wrong
