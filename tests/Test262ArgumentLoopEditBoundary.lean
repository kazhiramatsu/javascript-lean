import Test262ArgumentLoopEdit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentLoopEdit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentLoopEdit.lexAll s | return false
  return (ArgumentLoopEdit.parse ts).isSome

theorem excluded_strict_eq : admitted r#"function two(){function f(){var ans=4;for(let i=0;i<3;i++){if(i===1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}two();"# = false := by kernel_rfl
theorem excluded_split_eq : admitted r#"function two(){function f(){var ans=4;for(let i=0;i<3;i++){if(i= =1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}two();"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"function two(){function f(){var ans=4;for(let i=0;i<3;i
++){if(i==1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}two();"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"function one(){function f(x){Object.defineProperty(arguments,0,{value:9});assert.sameValue(arguments[0],9);}for(let i=0;i<2;i++) f(4,6);}one();"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function Object(){function f(){Object.defineProperty(arguments,0,{value:9});assert.sameValue(arguments[0],9);}for(let i=0;i<2;i++) f(4,6);}Object();"# = false := by kernel_rfl
theorem excluded_different : admitted r#"function one(){function f(){Object.defineProperty(arguments,0,{value:9});assert.sameValue(arguments[0],9);}for(let i=0;i<2;i++) f(4,6);}two();"# = false := by kernel_rfl
theorem excluded_no_body : admitted r#""# = false := by kernel_rfl
theorem excluded_tail : admitted r#"function two(){function f(){var ans=4;for(let i=0;i<3;i++){if(i==1){Object.defineProperty(arguments,0,{value:9});ans=9;}assert.sameValue(arguments[0],ans);}}for(let i=0;i<2;i++) f(4,6);}two();;"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_strict_eq
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_split_eq
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_newline
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_binding
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_shadow
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_different
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_no_body
#print axioms JsProof.Test262.ArgumentLoopEdit.Boundary.excluded_tail

end JsProof.Test262.ArgumentLoopEdit.Boundary
