import Test262BigIntMethodRealm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BigIntMethodRealm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem missing : accepted "var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem caller : accepted "var far=$262.createRealm().global;var box=Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem wrong_bind : accepted "var far=$262.createRealm().global;var box=far.Object(box.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem wrong_callee : accepted "var far=$262.createRealm().global;var box=far.Object(far.BigInt(0n));assert.sameValue(far.BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem wrong_subject : accepted "var far=$262.createRealm().global;var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(far),0n);" = false := by kernel_rfl

theorem no_object : accepted "var far=$262.createRealm().global;var box=far.Number(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem same_name : accepted "var far=$262.createRealm().global;var far=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(far),0n);" = false := by kernel_rfl

theorem shadow : accepted "var far=$262.createRealm().global;var BigInt=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(BigInt),0n);" = false := by kernel_rfl

theorem missing_global : accepted "var far=$262.createRealm();var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem factory_arg : accepted "var far=$262.createRealm(1).global;var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

theorem unexpected : accepted "var far=$262.createRealm().global;var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);throw 0;" = false := by kernel_rfl

theorem foreign_slot : accepted "var far=$262.createRealm().global;var box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.toLocaleString.call(box),0n);" = false := by kernel_rfl

theorem prebound : accepted "var far=$262.createRealm().global;let box=far.Object(far.BigInt(0n));assert.sameValue(BigInt.prototype.valueOf.call(box),0n);" = false := by kernel_rfl

end JsProof.Test262.BigIntMethodRealm.Boundary

#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.missing
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.caller
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.wrong_bind
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.wrong_callee
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.wrong_subject
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.no_object
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.same_name
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.shadow
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.missing_global
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.factory_arg
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.unexpected
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.foreign_slot
#print axioms JsProof.Test262.BigIntMethodRealm.Boundary.prebound
