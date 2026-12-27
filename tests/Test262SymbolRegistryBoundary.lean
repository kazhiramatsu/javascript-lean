import Test262SymbolRegistry
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolRegistry.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reserved : accepted "var Symbol = Symbol(); assert.sameValue(Symbol,Symbol);" = false := by kernel_rfl

theorem duplicate : accepted "var x = Symbol(); var x = Symbol(); assert.sameValue(x,x);" = false := by kernel_rfl

theorem readonly : accepted "const x = Symbol(); x = Symbol(); assert.sameValue(x,x);" = false := by kernel_rfl

theorem unbound : accepted "assert.sameValue(Symbol.for(key), Symbol.for(key));" = false := by kernel_rfl

theorem wrong_receiver : accepted "assert.sameValue(Other.keyFor(Symbol()), undefined);" = false := by kernel_rfl

theorem arguments_escape : accepted "assert.sameValue(typeof arguments, \"object\");" = false := by kernel_rfl

theorem unsupported_hook : accepted "assert.sameValue(Symbol.for({toString:function() { alert(); return \"x\"; }}),Symbol.for(\"x\"));" = false := by kernel_rfl

theorem line_break : accepted "assert.sameValue(Symbol.for({toString:function() { return\n\"x\"; }}),Symbol.for(\"x\"));" = false := by kernel_rfl

theorem throw_line_break : accepted "assert.throws(Test262Error, function() { Symbol.for({toString:function() { throw/*\n*/new Test262Error(); }}); });" = false := by kernel_rfl

theorem after_script : accepted "assert.sameValue(Symbol.for(\"x\"),Symbol.for(\"x\")); mutate();" = false := by kernel_rfl

end JsProof.Test262.SymbolRegistry.Boundary

#print axioms JsProof.Test262.SymbolRegistry.Boundary.reserved
#print axioms JsProof.Test262.SymbolRegistry.Boundary.duplicate
#print axioms JsProof.Test262.SymbolRegistry.Boundary.readonly
#print axioms JsProof.Test262.SymbolRegistry.Boundary.unbound
#print axioms JsProof.Test262.SymbolRegistry.Boundary.wrong_receiver
#print axioms JsProof.Test262.SymbolRegistry.Boundary.arguments_escape
#print axioms JsProof.Test262.SymbolRegistry.Boundary.unsupported_hook
#print axioms JsProof.Test262.SymbolRegistry.Boundary.line_break
#print axioms JsProof.Test262.SymbolRegistry.Boundary.throw_line_break
#print axioms JsProof.Test262.SymbolRegistry.Boundary.after_script
