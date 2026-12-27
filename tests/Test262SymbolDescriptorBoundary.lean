import Test262SymbolDescriptor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolDescriptor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unknown_method : accepted "verifyProperty(Symbol.prototype,Symbol.iterator,{writable:false, enumerable:false, configurable:true});" = false := by kernel_rfl

theorem another_slot : accepted "verifyProperty(Symbol.prototype[Symbol.toStringTag],\"length\",{value:1,writable:false, enumerable:false, configurable:true});" = false := by kernel_rfl

theorem repeated_field : accepted "verifyProperty(Symbol.prototype,Symbol.toPrimitive,{writable:true,writable:false, enumerable:false, configurable:true});" = false := by kernel_rfl

theorem unbound_value : accepted "verifyProperty(Symbol.prototype[Symbol.toPrimitive],\"name\",{value:readName(),writable:false, enumerable:false, configurable:true});" = false := by kernel_rfl

theorem helper_options : accepted "verifyProperty(Symbol.prototype,Symbol.toPrimitive,{writable:false, enumerable:false, configurable:true},{restore:true});" = false := by kernel_rfl

theorem wrong_owner : accepted "var copy = Object.getOwnPropertyDescriptor(BigInt.prototype,\"description\"); verifyProperty(Symbol.prototype,\"description\",{enumerable:false,configurable:true});" = false := by kernel_rfl

theorem wrong_key : accepted "var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,\"constructor\"); verifyProperty(Symbol.prototype,\"description\",{enumerable:false,configurable:true});" = false := by kernel_rfl

theorem stale_binding : accepted "var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\"); assert.sameValue(typeof wrong.get, \"function\"); verifyProperty(Symbol.prototype,\"description\",{enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow : accepted "var Symbol = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\"); verifyProperty(Symbol.prototype,\"description\",{enumerable:false,configurable:true});" = false := by kernel_rfl

theorem trailing : accepted "var copy = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\"); verifyProperty(Symbol.prototype,\"description\",{enumerable:false,configurable:true}); mutate();" = false := by kernel_rfl

end JsProof.Test262.SymbolDescriptor.Boundary

#print axioms JsProof.Test262.SymbolDescriptor.Boundary.unknown_method
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.another_slot
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.repeated_field
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.unbound_value
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.helper_options
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.wrong_owner
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.wrong_key
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.stale_binding
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.shadow
#print axioms JsProof.Test262.SymbolDescriptor.Boundary.trailing
