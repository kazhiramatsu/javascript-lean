import Test262SymbolDescriptor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolDescriptor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem data_slot : checked r#"verifyProperty(Symbol.prototype,Symbol.toPrimitive,{writable:false, enumerable:false, configurable:true});"# = some true := by kernel_rfl

theorem data_length : checked r#"verifyProperty(Symbol.prototype[Symbol.toPrimitive],"length",{configurable:true, value:1, enumerable:false, writable:false,});"# = some true := by kernel_rfl

theorem data_name : checked r#"verifyProperty(Symbol.prototype[Symbol.toPrimitive],"name",{value:"[Symbol.toPrimitive]",writable:false, enumerable:false, configurable:true});"# = some true := by kernel_rfl

theorem data_wrong_writable : checked r#"verifyProperty(Symbol.prototype,Symbol.toPrimitive,{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem data_wrong_length : checked r#"verifyProperty(Symbol.prototype[Symbol.toPrimitive],"length",{value:0,writable:false, enumerable:false, configurable:true});"# = some false := by kernel_rfl

theorem data_wrong_name : checked r#"verifyProperty(Symbol.prototype[Symbol.toPrimitive],"name",{value:"toPrimitive",writable:false, enumerable:false, configurable:true});"# = some false := by kernel_rfl

theorem data_wrong_enumerable : checked r#"verifyProperty(Symbol.prototype,Symbol.toPrimitive,{writable:false,enumerable:true,configurable:true});"# = some false := by kernel_rfl

theorem data_wrong_configurable : checked r#"verifyProperty(Symbol.prototype,Symbol.toPrimitive,{writable:false,enumerable:false,configurable:false});"# = some false := by kernel_rfl

end JsProof.Test262.SymbolDescriptor.Controls

#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_slot
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_length
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_name
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_wrong_writable
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_wrong_length
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_wrong_name
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_wrong_enumerable
#print axioms JsProof.Test262.SymbolDescriptor.Controls.data_wrong_configurable
