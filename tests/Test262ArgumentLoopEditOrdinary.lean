import Test262ArgumentLoopEdit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentLoopEdit.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentLoopEdit.lexAll s | none
  let c ← ArgumentLoopEdit.parse ts
  return ArgumentLoopEdit.check c

theorem direct : checked r#"function one(){function f(){Object.defineProperty(arguments,0,{value:9});assert.sameValue(arguments[0],9);}for(let i=0;i<2;i++) f(4,6);}one();"# = some true := by kernel_rfl
theorem middle : checked r#"function two(){function f(){var ans=4;for(let i=0;i<3;i++){if(i==1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}two();"# = some true := by kernel_rfl
theorem last : checked r#"function three(){function f(){var ans=4;for(let i=0;i<5;i++){if(i==4){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}three();"# = some true := by kernel_rfl
theorem first : checked r#"function four(){function f(){var ans=4;for(let i=0;i<3;i++){if(i==0){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}four();"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentLoopEdit.Ordinary.direct
#print axioms JsProof.Test262.ArgumentLoopEdit.Ordinary.middle
#print axioms JsProof.Test262.ArgumentLoopEdit.Ordinary.last
#print axioms JsProof.Test262.ArgumentLoopEdit.Ordinary.first

end JsProof.Test262.ArgumentLoopEdit.Ordinary
