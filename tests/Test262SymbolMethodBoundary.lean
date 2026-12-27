import Test262SymbolMethod
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolMethod.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem owner : accepted "var fn = BigInt.prototype.valueOf; assert.throws(TypeError,function(){ fn.call(Symbol()); });" = false := by kernel_rfl

theorem key : accepted "assert.sameValue(Symbol.iterator[Symbol.iterator](),Symbol.iterator);" = false := by kernel_rfl

theorem shadow : accepted "var Symbol = Symbol.prototype.valueOf; assert.sameValue(typeof Symbol,\"function\");" = false := by kernel_rfl

theorem getter_alias : accepted "var getter = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\").set; assert.sameValue(typeof getter, \"function\");" = false := by kernel_rfl

theorem prototype_alias : accepted "var getter = Object.getOwnPropertyDescriptor(Object.prototype,\"description\").get; assert.sameValue(typeof getter, \"function\");" = false := by kernel_rfl

theorem wrong_target : accepted "const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\").get; assert.throws(TypeError,function(){ notGetter.call(0); });" = false := by kernel_rfl

theorem target_reassigned : accepted "const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\").get; getter = Symbol.prototype.valueOf; assert.throws(TypeError, function(){ getter.call(0); });" = false := by kernel_rfl

theorem duplicate : accepted "const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\").get; var getter = Symbol.prototype.valueOf; assert.throws(TypeError,function(){ getter.call(0); });" = false := by kernel_rfl

theorem computed_hint : accepted "assert.sameValue(Symbol.iterator[Symbol.toPrimitive](unbound),Symbol.iterator);" = false := by kernel_rfl

theorem unsupported_proxy : accepted "const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,\"description\").get; assert.throws(TypeError, function() { getter.call(new Proxy({},makeHandler())); });" = false := by kernel_rfl

theorem unbound_arguments : accepted "assert.sameValue(Symbol.prototype.valueOf.call(arguments),Symbol());" = false := by kernel_rfl

theorem trailing : accepted "assert.sameValue(Symbol().description, undefined); mutate();" = false := by kernel_rfl

end JsProof.Test262.SymbolMethod.Boundary

#print axioms JsProof.Test262.SymbolMethod.Boundary.owner
#print axioms JsProof.Test262.SymbolMethod.Boundary.key
#print axioms JsProof.Test262.SymbolMethod.Boundary.shadow
#print axioms JsProof.Test262.SymbolMethod.Boundary.getter_alias
#print axioms JsProof.Test262.SymbolMethod.Boundary.prototype_alias
#print axioms JsProof.Test262.SymbolMethod.Boundary.wrong_target
#print axioms JsProof.Test262.SymbolMethod.Boundary.target_reassigned
#print axioms JsProof.Test262.SymbolMethod.Boundary.duplicate
#print axioms JsProof.Test262.SymbolMethod.Boundary.computed_hint
#print axioms JsProof.Test262.SymbolMethod.Boundary.unsupported_proxy
#print axioms JsProof.Test262.SymbolMethod.Boundary.unbound_arguments
#print axioms JsProof.Test262.SymbolMethod.Boundary.trailing
