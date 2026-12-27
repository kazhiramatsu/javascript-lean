import Test262PrimitiveProto
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrimitiveProto.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem slot_number : checked r#"assert.sameValue(Number.prototype.constructor,Number);"# = some true := by kernel_rfl

theorem slot_symbol : checked r#"assert.sameValue(Symbol.prototype.constructor,Symbol);"# = some true := by kernel_rfl

theorem slot_base : checked r#"assert.sameValue(Object.prototype.constructor,Object);"# = some true := by kernel_rfl

theorem slot_ctor : checked r#"assert.sameValue(Function.prototype.constructor,Function);"# = some true := by kernel_rfl

theorem slot_array : checked r#"assert.sameValue(Array.prototype.constructor,Array);"# = some true := by kernel_rfl

theorem slot_wrong_identity : checked r#"assert.sameValue(BigInt.prototype.constructor,Symbol);"# = some false := by kernel_rfl

theorem slot_other_constructor : checked r#"assert.sameValue(WeakMap.prototype.constructor,Map);"# = some false := by kernel_rfl

theorem slot_shared_id : checked r#"assert.sameValue(ArrayBuffer.prototype.constructor,WeakSet);"# = some false := by kernel_rfl

end JsProof.Test262.PrimitiveProto.Controls

#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_number
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_symbol
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_base
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_ctor
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_array
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_wrong_identity
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_other_constructor
#print axioms JsProof.Test262.PrimitiveProto.Controls.slot_shared_id
