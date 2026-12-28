import Test262EntryFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryFailure.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← EntryFailure.parse ts
  return EntryFailure.check m helper p

theorem no_close : checked .both false r#"var seen=false; var src={ [Symbol.iterator]:function(){return {next:function(){return {done:false,value:'hello'};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(!seen,'visited');"# = some false := by kernel_rfl
theorem extra_close : checked .both false r#"var seen=false; var src={ [Symbol.iterator]:function(){return {next:function(){return 'bad';}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = some false := by kernel_rfl
theorem wrong_exception : checked .both false r#"function Fault(){} var src={ [Symbol.iterator]:function(){return {next:function(){return {done:false,value:{get 0(){throw new Fault();}}};}, return:function(){throw new Test262Error('closing');},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EntryFailure.Wrong.no_close
#print axioms JsProof.Test262.EntryFailure.Wrong.extra_close
#print axioms JsProof.Test262.EntryFailure.Wrong.wrong_exception
end JsProof.Test262.EntryFailure.Wrong
