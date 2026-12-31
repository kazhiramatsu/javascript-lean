import Test262ArgumentLoopEdit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentLoopEdit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentLoopEdit.lexAll s | none
  let c ← ArgumentLoopEdit.parse ts
  return ArgumentLoopEdit.check c

theorem old_after : checked r#"function stale(){function f(){Object.defineProperty(arguments,0,{value:9});assert.sameValue(arguments[0],4);}for(let i=0;i<2;i++) f(4,6);}stale();"# = some false := by kernel_rfl
theorem initial : checked r#"function prior(){function f(){var ans=5;for(let i=0;i<2;i++){if(i==1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}prior();"# = some false := by kernel_rfl
theorem wrong_index : checked r#"function otherIndex(){function f(){var ans=4;for(let i=0;i<3;i++){if(i==1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[1],ans);}}for(let i=0;i<2;i++) f(4,6);}otherIndex();"# = some false := by kernel_rfl
theorem later : checked r#"function badNext(){function f(){var ans=4;for(let i=0;i<3;i++){if(i==2){Object.defineProperty(arguments,0,{value:9});ans=0;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}badNext();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentLoopEdit.Wrong.old_after
#print axioms JsProof.Test262.ArgumentLoopEdit.Wrong.initial
#print axioms JsProof.Test262.ArgumentLoopEdit.Wrong.wrong_index
#print axioms JsProof.Test262.ArgumentLoopEdit.Wrong.later

end JsProof.Test262.ArgumentLoopEdit.Wrong
