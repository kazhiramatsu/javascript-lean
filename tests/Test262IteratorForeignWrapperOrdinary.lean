import Test262IteratorForeignWrapper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorForeignWrapper.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorForeignWrapper.lexAll s | none
  let c ← IteratorForeignWrapper.parse ts
  return IteratorForeignWrapper.check c

theorem three_actuals : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = some true := by kernel_rfl
theorem complete_twice : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:true,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,undefined),true,0);observe(local.next.call(wrapped,8),true,0);assert.throws(Boom,local.return.bind(wrapped));"# = some true := by kernel_rfl
theorem none : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = some true := by kernel_rfl
theorem text_actual : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,'hello'),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorForeignWrapper.Ordinary.three_actuals
#print axioms JsProof.Test262.IteratorForeignWrapper.Ordinary.complete_twice
#print axioms JsProof.Test262.IteratorForeignWrapper.Ordinary.none
#print axioms JsProof.Test262.IteratorForeignWrapper.Ordinary.text_actual

end JsProof.Test262.IteratorForeignWrapper.Ordinary
