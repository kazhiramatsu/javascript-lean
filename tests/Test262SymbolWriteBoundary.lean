import Test262SymbolWrite
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolWrite.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrapped : accepted "const s = Object(Symbol()); s.valueOf = 0; assert.sameValue(s.valueOf,0);" = false := by kernel_rfl

theorem wrong_binding : accepted "const s = Symbol(); assert.throws(TypeError,function(){t.toString = 0;});" = false := by kernel_rfl

theorem computed : accepted "const s = Symbol(); s[Symbol.match] = 0; assert.sameValue(s.valueOf(),s);" = false := by kernel_rfl

theorem effect : accepted "const s = Symbol(); assert.throws(TypeError,function(){s.valueOf = sideEffect();});" = false := by kernel_rfl

theorem unknown : accepted "const s = Symbol(); assert.throws(TypeError,function(){s.foo = 1;});" = false := by kernel_rfl

theorem catch_body : accepted "const s = Symbol(); assert.throws(TypeError,function(){s.valueOf = 0; throw new TypeError();});" = false := by kernel_rfl

theorem mutate : accepted "const s = Symbol(); s.toString = 0; s = Symbol(); assert.sameValue(s.valueOf(),s);" = false := by kernel_rfl

theorem shadow : accepted "var Symbol = Symbol(); assert.throws(TypeError,function(){Symbol.valueOf = 0;});" = false := by kernel_rfl

theorem missing : accepted "var s = Symbol(); assert.sameValue(s.valueOf(),s);" = false := by kernel_rfl

theorem extra : accepted "var s = Symbol(); assert.throws(TypeError,function(){s.valueOf = 0;}); runNext();" = false := by kernel_rfl

end JsProof.Test262.SymbolWrite.Boundary

#print axioms JsProof.Test262.SymbolWrite.Boundary.wrapped
#print axioms JsProof.Test262.SymbolWrite.Boundary.wrong_binding
#print axioms JsProof.Test262.SymbolWrite.Boundary.computed
#print axioms JsProof.Test262.SymbolWrite.Boundary.effect
#print axioms JsProof.Test262.SymbolWrite.Boundary.unknown
#print axioms JsProof.Test262.SymbolWrite.Boundary.catch_body
#print axioms JsProof.Test262.SymbolWrite.Boundary.mutate
#print axioms JsProof.Test262.SymbolWrite.Boundary.shadow
#print axioms JsProof.Test262.SymbolWrite.Boundary.missing
#print axioms JsProof.Test262.SymbolWrite.Boundary.extra
