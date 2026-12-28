import Test262ApplyEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ApplyEffects.Rest

private def checked (s : String) : Option Bool := do
  let .ok ts := ApplyEffects.lexAll s | none
  let p ← ApplyEffects.parse ts
  return ApplyEffects.check true p

theorem two_absent : checked r#"let count=0;function fn(...args){count++; return args;} let object=new Function();Object.defineProperty(object,"length",{get(){return 2;}});assert.compareArray(Reflect.apply(fn,null,object),[undefined,undefined]);assert.sameValue(count,1);"# = some true := by kernel_rfl
theorem empty : checked r#"let count=0;function fn(...args){count++; return args;} let object=new Function();Object.defineProperty(object,"length",{get(){return 0;}});assert.compareArray(Reflect.apply(fn,null,object),[]);assert.sameValue(count,1);"# = some true := by kernel_rfl
theorem wrong_size : checked r#"let count=0;function fn(...args){count++; return args;} let object=new Function();Object.defineProperty(object,"length",{get(){return 1;}});assert.compareArray(Reflect.apply(fn,null,object),[undefined,undefined]);assert.sameValue(count,1);"# = some false := by kernel_rfl
theorem wrong_element : checked r#"let count=0;function fn(...args){count++; return args;} let object=new Function();Object.defineProperty(object,"length",{get(){return 1;}});assert.compareArray(Reflect.apply(fn,null,object),[null]);assert.sameValue(count,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ApplyEffects.Rest.two_absent
#print axioms JsProof.Test262.ApplyEffects.Rest.empty
#print axioms JsProof.Test262.ApplyEffects.Rest.wrong_size
#print axioms JsProof.Test262.ApplyEffects.Rest.wrong_element

end JsProof.Test262.ApplyEffects.Rest
