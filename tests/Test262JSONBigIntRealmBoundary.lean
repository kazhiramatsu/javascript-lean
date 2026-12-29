import Test262JSONBigIntRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONBigIntRealm.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONBigIntRealm.lexAll s | return false
  return (JSONBigIntRealm.parse ts).isSome

theorem excluded_home : admitted r#"assert.throws(TypeError,()=>JSON.stringify(0n));"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var R=$262.createRealm().global;var a=Q.Object(R.BigInt(27));BigInt.prototype.toJSON=function(){return this.toString();};assert.throws(TypeError,()=>JSON.stringify(a));R.BigInt.prototype.toJSON=function(){return this.toString();};assert.sameValue(JSON.stringify(a),'"27"');"# = false := by kernel_rfl
theorem excluded_dup : admitted r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));BigInt.prototype.toJSON=function(){return this.toString();};assert.throws(TypeError,()=>JSON.stringify(a));R.BigInt.prototype.toJSON=function(){return this.toString();};assert.sameValue(JSON.stringify(a),'"27"');"# = false := by kernel_rfl
theorem excluded_bypass : admitted r#"var R=$262.createRealm().global;var a=R.Object(R.BigInt(27));assert.throws(TypeError,()=>R.JSON.stringify(a));"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONBigIntRealm.Boundary.excluded_home
#print axioms JsProof.Test262.JSONBigIntRealm.Boundary.excluded_other
#print axioms JsProof.Test262.JSONBigIntRealm.Boundary.excluded_dup
#print axioms JsProof.Test262.JSONBigIntRealm.Boundary.excluded_bypass

end JsProof.Test262.JSONBigIntRealm.Boundary
