import Test262IteratorForeignWrapper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorForeignWrapper.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorForeignWrapper.lexAll s | return false
  return (IteratorForeignWrapper.parse ts).isSome

theorem excluded_shadow : admitted r#"class Iterator extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Iterator();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Iterator,local.return.bind(wrapped));"# = false := by kernel_rfl
theorem excluded_misbound : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Boom,local.return.bind(input));"# = false := by kernel_rfl
theorem excluded_wrapped_local : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(local,7,true,null),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(local);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = false := by kernel_rfl
theorem excluded_unrelated_error : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Error,local.return.bind(wrapped));"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const local=$262.createRealm().global;const wrapped=local.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw
new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Boom,local.return.bind(wrapped));"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"class Boom extends Error{} function observe({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(value,expectedValue);} const input={next(value){return {done:false,value:arguments.length};},return(){throw new Boom();},throw:(value)=>({done:true,value}),};const local=Iterator.from(input); const remote=$262.createRealm().global;const wrapped=remote.Iterator.from(input);observe(local.next.call(wrapped,7,true,null),false,0);assert.throws(Boom,local.return.bind(wrapped));input.return();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_misbound
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_wrapped_local
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_unrelated_error
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorForeignWrapper.Boundary.excluded_suffix

end JsProof.Test262.IteratorForeignWrapper.Boundary
