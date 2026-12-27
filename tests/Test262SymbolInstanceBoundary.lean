import Test262SymbolInstance
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolInstance.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong : accepted "assert.sameValue(Reflect.getPrototypeOf(Symbol()).constructor,Symbol);" = false := by kernel_rfl

theorem plain : accepted "assert.sameValue(Object.getPrototypeOf(Object('x')).constructor,Symbol);" = false := by kernel_rfl

theorem dup : accepted "var a=Symbol();var a=Object(Symbol());assert.throws(TypeError,function(){a();});" = false := by kernel_rfl

theorem shadow : accepted "var Symbol=Symbol();var a=Object(Symbol());assert.throws(TypeError,function(){a();});" = false := by kernel_rfl

theorem misleading : accepted "var x=Symbol();var y=Object(Symbol());assert.throws(TypeError,function(){new Symbol();});" = false := by kernel_rfl

theorem sideEffect : accepted "var x=Symbol();var y=Object(Symbol());assert.throws(TypeError,function(){x(boom());});" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue(Object.getPrototypeOf(Symbol()).constructor,Symbol);bad();" = false := by kernel_rfl

theorem mutate : accepted "var x=Symbol();var y=Object(Symbol());x=Symbol;assert.throws(TypeError,function(){x();});" = false := by kernel_rfl

end JsProof.Test262.SymbolInstance.Boundary

#print axioms JsProof.Test262.SymbolInstance.Boundary.wrong
#print axioms JsProof.Test262.SymbolInstance.Boundary.plain
#print axioms JsProof.Test262.SymbolInstance.Boundary.dup
#print axioms JsProof.Test262.SymbolInstance.Boundary.shadow
#print axioms JsProof.Test262.SymbolInstance.Boundary.misleading
#print axioms JsProof.Test262.SymbolInstance.Boundary.sideEffect
#print axioms JsProof.Test262.SymbolInstance.Boundary.tail
#print axioms JsProof.Test262.SymbolInstance.Boundary.mutate
