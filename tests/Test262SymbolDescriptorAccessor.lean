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

theorem accessor_getter : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); assert.sameValue(typeof copy.get, "function"); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem accessor_setter : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); assert.sameValue(copy.set, undefined); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem accessor_absent : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); assert.sameValue(copy.writable, undefined); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem accessor_missing : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); assert.sameValue(typeof copy.get, "undefined"); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem accessor_wrong_setter : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); assert.sameValue(copy.set, false); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem accessor_wrong_writable : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); assert.sameValue(copy.writable, false); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem accessor_wrong_configurable : checked r#"var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,"description"); verifyProperty(Symbol.prototype,"description",{enumerable:false,configurable:false});"# = some false := by kernel_rfl

end JsProof.Test262.SymbolDescriptor.Controls

#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_getter
#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_setter
#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_absent
#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_missing
#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_wrong_setter
#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_wrong_writable
#print axioms JsProof.Test262.SymbolDescriptor.Controls.accessor_wrong_configurable
