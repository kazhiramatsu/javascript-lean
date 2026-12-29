import Test262IteratorForeignWrapper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorForeignWrapper.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorForeignWrapper.lexAll s | none
  let c ← IteratorForeignWrapper.parse ts
  return IteratorForeignWrapper.check c

theorem outer_length : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,11),false,1);assert.throws(Boom,local.return.bind(wrapped));"# = some false := by kernel_rfl
theorem wrong_done : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),true,0);assert.throws(Boom,local.return.bind(wrapped));"# = some false := by kernel_rfl
theorem changed_later : checked r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:true,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,undefined),true,0);observe(local.next.call(wrapped,8),true,1);assert.throws(Boom,local.return.bind(wrapped));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorForeignWrapper.Wrong.outer_length
#print axioms JsProof.Test262.IteratorForeignWrapper.Wrong.wrong_done
#print axioms JsProof.Test262.IteratorForeignWrapper.Wrong.changed_later

end JsProof.Test262.IteratorForeignWrapper.Wrong
