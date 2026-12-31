import Test262FunctionRestNames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionRestNames.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionRestNames.lexAll s | none
  let c ← FunctionRestNames.parse ts
  return FunctionRestNames.check c

theorem arrow_join : checked r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");"# = some true := by kernel_rfl
theorem arrow_empty : checked r#"var f3=(...yield)=>yield+9;assert.sameValue(f3(),"9");"# = some true := by kernel_rfl
theorem fixed_first : checked r#"function g3(x, ...eval) { return eval + x; } assert.sameValue(g3(10,3,7), "3,710");"# = some true := by kernel_rfl
theorem only_first : checked r#"function g1(x,...let){return let+x;}assert.sameValue(g1(3),"3");"# = some true := by kernel_rfl
theorem arrow_eval : checked r#"var f1=(...eval)=>eval+8;assert.sameValue(f1(4),"48");"# = some true := by kernel_rfl
theorem no_space : checked r#"function g2(x,...yield){return/**/yield+x;}assert.sameValue(g2(1,0),"01");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionRestNames.Ordinary.arrow_join
#print axioms JsProof.Test262.FunctionRestNames.Ordinary.arrow_empty
#print axioms JsProof.Test262.FunctionRestNames.Ordinary.fixed_first
#print axioms JsProof.Test262.FunctionRestNames.Ordinary.only_first
#print axioms JsProof.Test262.FunctionRestNames.Ordinary.arrow_eval
#print axioms JsProof.Test262.FunctionRestNames.Ordinary.no_space

end JsProof.Test262.FunctionRestNames.Ordinary
