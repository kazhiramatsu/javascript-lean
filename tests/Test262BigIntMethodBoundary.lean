import Test262BigIntMethod
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BigIntMethod.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem empty : accepted "" = false := by kernel_rfl

theorem typeof_only : accepted "assert.sameValue(typeof BigInt,\"function\");" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue((1n).toString(),\"1\");evil();" = false := by kernel_rfl

theorem unary : accepted "assert.sameValue(-1n.toString(),\"1\");" = false := by kernel_rfl

theorem line_throw : accepted "var obj={valueOf:function(){throw\nnew Test262Error(\"x\")}};assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem line_return : accepted "assert.sameValue((1n).toString({valueOf:function(){return\n16;}}),\"1\");" = false := by kernel_rfl

theorem line_increment : accepted "for(let r=2;r<=36;r\n++){assert.sameValue((1n).toString(r),\"1\");}" = false := by kernel_rfl

theorem same_line : accepted "assert.sameValue((1n).toString(),\"1\")assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem other_realm : accepted "var other=$262.createRealm().global;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem unknown : accepted "assert.sameValue(f.call(1n),1n);" = false := by kernel_rfl

theorem duplicate : accepted "var f=BigInt.prototype.toString;var f=1n;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem unbound_loop : accepted "for(let r=2;r<=36;r++){assert.sameValue((1n).toString(j),\"1\");}" = false := by kernel_rfl

theorem regular_negative : accepted "assert.sameValue(1n.valueOf(),1);" = false := by kernel_rfl

theorem unknown_receiver : accepted "assert.sameValue(BigInt.prototype.valueOf.call(globalThis),1n);" = false := by kernel_rfl

theorem hex_upper : accepted "assert.sameValue((10n).toLocaleString(),\"10\");" = false := by kernel_rfl

theorem shadow_0 : accepted "var BigInt=BigInt.prototype.toString;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem shadow_1 : accepted "var Symbol=BigInt.prototype.toString;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem shadow_2 : accepted "var arguments=BigInt.prototype.toString;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem shadow_3 : accepted "var eval=BigInt.prototype.toString;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem shadow_4 : accepted "var assert=BigInt.prototype.toString;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

theorem shadow_5 : accepted "var Number=BigInt.prototype.toString;assert.sameValue((1n).toString(),\"1\");" = false := by kernel_rfl

end JsProof.Test262.BigIntMethod.Boundary

#print axioms JsProof.Test262.BigIntMethod.Boundary.empty
#print axioms JsProof.Test262.BigIntMethod.Boundary.typeof_only
#print axioms JsProof.Test262.BigIntMethod.Boundary.tail
#print axioms JsProof.Test262.BigIntMethod.Boundary.unary
#print axioms JsProof.Test262.BigIntMethod.Boundary.line_throw
#print axioms JsProof.Test262.BigIntMethod.Boundary.line_return
#print axioms JsProof.Test262.BigIntMethod.Boundary.line_increment
#print axioms JsProof.Test262.BigIntMethod.Boundary.same_line
#print axioms JsProof.Test262.BigIntMethod.Boundary.other_realm
#print axioms JsProof.Test262.BigIntMethod.Boundary.unknown
#print axioms JsProof.Test262.BigIntMethod.Boundary.duplicate
#print axioms JsProof.Test262.BigIntMethod.Boundary.unbound_loop
#print axioms JsProof.Test262.BigIntMethod.Boundary.regular_negative
#print axioms JsProof.Test262.BigIntMethod.Boundary.unknown_receiver
#print axioms JsProof.Test262.BigIntMethod.Boundary.hex_upper
#print axioms JsProof.Test262.BigIntMethod.Boundary.shadow_0
#print axioms JsProof.Test262.BigIntMethod.Boundary.shadow_1
#print axioms JsProof.Test262.BigIntMethod.Boundary.shadow_2
#print axioms JsProof.Test262.BigIntMethod.Boundary.shadow_3
#print axioms JsProof.Test262.BigIntMethod.Boundary.shadow_4
#print axioms JsProof.Test262.BigIntMethod.Boundary.shadow_5
