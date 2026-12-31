import Test262FunctionRestNames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionRestNames.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionRestNames.lexAll s | none
  let c ← FunctionRestNames.parse ts
  return FunctionRestNames.check c

theorem added : checked r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "15");"# = some false := by kernel_rfl
theorem dropped_fixed : checked r#"function g3(x, ...eval) { return eval + x; } assert.sameValue(g3(10,3,7), "10,3,710");"# = some false := by kernel_rfl
theorem missed_separator : checked r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "357");"# = some false := by kernel_rfl
theorem coerced_zero : checked r#"var f1=(...eval)=>eval+0;assert.sameValue(f1(),"00");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionRestNames.Wrong.added
#print axioms JsProof.Test262.FunctionRestNames.Wrong.dropped_fixed
#print axioms JsProof.Test262.FunctionRestNames.Wrong.missed_separator
#print axioms JsProof.Test262.FunctionRestNames.Wrong.coerced_zero

end JsProof.Test262.FunctionRestNames.Wrong
