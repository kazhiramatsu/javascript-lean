import Test262PrimitiveDescriptor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrimitiveDescriptor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flags_constructor : checked r#"verifyProperty(BigInt.prototype,"constructor",{value:BigInt,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem flags_reference : checked r#"verifyProperty(Symbol.prototype,"constructor",{value:BigInt,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem flags_permuted : checked r#"verifyProperty(Date.prototype,'constructor',{enumerable:false,value:Date,configurable:true,writable:true,});"# = some true := by kernel_rfl

theorem flags_absent : checked r#"verifyProperty(Set.prototype,"constructor",{writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem flags_readonly : checked r#"verifyProperty(Array.prototype,"constructor",{value:Array,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem flags_enumerable : checked r#"verifyProperty(Number.prototype,"constructor",{value:Number,writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl

theorem flags_configurable : checked r#"verifyProperty(AggregateError.prototype,"constructor",{value:AggregateError,writable:true,enumerable:false,configurable:false});"# = some false := by kernel_rfl

theorem flags_writable : checked r#"verifyProperty(Atomics,Symbol.toStringTag,{value:"Atomics",writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem flags_symbol : checked r#"verifyProperty(Symbol.prototype,Symbol.toStringTag,{value:"Symbol",writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem flags_wrong_case : checked r#"verifyProperty(Set.prototype,Symbol.toStringTag,{value:"set",writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem flags_namespace : checked r#"verifyProperty(JSON,Symbol.toStringTag,{value:"JSON",writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem flags_reserved : checked r#"verifyProperty(Math,Symbol.toStringTag,{value:"unlikelyValue",writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

end JsProof.Test262.PrimitiveDescriptor.Controls

#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_constructor
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_reference
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_permuted
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_absent
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_readonly
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_enumerable
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_configurable
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_writable
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_symbol
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_wrong_case
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_namespace
#print axioms JsProof.Test262.PrimitiveDescriptor.Controls.flags_reserved
