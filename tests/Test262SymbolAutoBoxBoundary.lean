import Test262SymbolAutoBox
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolAutoBox.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "var Symbol=Symbol();Symbol.a=1;assert.sameValue(Symbol.a,undefined);" = false := by kernel_rfl

theorem cross : accepted "var sym=Symbol();sym.a=0;assert.sameValue(other.a,undefined);" = false := by kernel_rfl

theorem box : accepted "var sym=Object(Symbol());sym.a=0;assert.sameValue(sym.a,undefined);" = false := by kernel_rfl

theorem callback : accepted "assert.throws(TypeError,function(){var s=Symbol();t.a=1;});" = false := by kernel_rfl

theorem escaped : accepted "assert.throws(TypeError,function(){var s=Symbol();s.a=1;});s.a=1;" = false := by kernel_rfl

theorem tail : accepted "var sym=Symbol();sym.a=0;assert.sameValue(sym.a,undefined);other();" = false := by kernel_rfl

theorem foreign : accepted "var sym=Symbol();sym[Symbol.asyncDispose]=1;assert.sameValue(sym.a,undefined);" = false := by kernel_rfl

theorem reserved_proto : SymbolMissing.free (PrimitiveHome.key "__proto__") = false := by kernel_rfl

theorem reserved_root : SymbolMissing.free (PrimitiveHome.key "hasOwnProperty") = false := by kernel_rfl

theorem reserved_symbol : SymbolMissing.free (PrimitiveHome.key "description") = false := by kernel_rfl

theorem reserved_token : SymbolMissing.free (.symbol Symbols.Constant.toPrimitive.id) = false := by kernel_rfl

end JsProof.Test262.SymbolAutoBox.Boundary

#print axioms JsProof.Test262.SymbolAutoBox.Boundary.shadow
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.cross
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.box
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.callback
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.escaped
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.tail
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.foreign

#print axioms JsProof.Test262.SymbolAutoBox.Boundary.reserved_proto
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.reserved_root
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.reserved_symbol
#print axioms JsProof.Test262.SymbolAutoBox.Boundary.reserved_token
