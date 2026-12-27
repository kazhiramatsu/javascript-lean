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

theorem parent_object : checked r#"assert.sameValue(Object.getPrototypeOf(Object.prototype),null);"# = some true := by kernel_rfl

theorem parent_wrong_null : checked r#"var parent=Object.getPrototypeOf(Object.prototype);assert.sameValue(parent,Object.prototype);"# = some false := by kernel_rfl

theorem parent_global : checked r#"assert.sameValue(Object.getPrototypeOf(Math),Object.prototype);"# = some true := by kernel_rfl

theorem parent_not_function : checked r#"var parent=Object.getPrototypeOf(Math);assert.sameValue(parent,Function.prototype);"# = some false := by kernel_rfl

theorem parent_intrinsic : checked r#"assert.sameValue(Object.getPrototypeOf(Symbol),Function.prototype);"# = some true := by kernel_rfl

theorem parent_proto : checked r#"var parent=Object.getPrototypeOf(BigInt.prototype);assert.sameValue(parent,Object.prototype);"# = some true := by kernel_rfl

theorem parent_ctor : checked r#"assert.sameValue(Object.getPrototypeOf(AggregateError),Error);"# = some true := by kernel_rfl

theorem parent_wrong_error : checked r#"var parent=Object.getPrototypeOf(AggregateError);assert.sameValue(parent,Error.prototype);"# = some false := by kernel_rfl

theorem parent_prototype : checked r#"assert.sameValue(Object.getPrototypeOf(AggregateError.prototype),Error.prototype);"# = some true := by kernel_rfl

theorem parent_wrong_proto : checked r#"var parent=Object.getPrototypeOf(AggregateError.prototype);assert.sameValue(parent,Object.prototype);"# = some false := by kernel_rfl

theorem parent_alias : checked r#"assert.sameValue(Object.getPrototypeOf(WeakSet.prototype),Object.prototype);"# = some true := by kernel_rfl

theorem parent_wrong_alias : checked r#"var parent=Object.getPrototypeOf(ArrayBuffer);assert.sameValue(parent,null);"# = some false := by kernel_rfl

theorem parent_async_free : checked r#"assert.sameValue(Object.getPrototypeOf(Function.prototype),Object.prototype);"# = some true := by kernel_rfl

theorem parent_iterator : checked r#"var parent=Object.getPrototypeOf(Iterator);assert.sameValue(parent,Function.prototype);"# = some true := by kernel_rfl

end JsProof.Test262.PrimitiveProto.Controls

#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_object
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_wrong_null
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_global
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_not_function
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_intrinsic
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_proto
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_ctor
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_wrong_error
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_prototype
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_wrong_proto
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_alias
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_wrong_alias
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_async_free
#print axioms JsProof.Test262.PrimitiveProto.Controls.parent_iterator
