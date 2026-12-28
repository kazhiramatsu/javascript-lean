import Test262EntryFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryFailure.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (EntryFailure.parse ts).isSome

theorem excluded_alias : admitted r#"var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:null};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(seen);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_global : admitted r#"var seen=false; var src={ [Symbol.iterator]:function(){var seen=false; return {next:function(){if(seen){throw new Test262Error('twice');} seen=true; return {done:false,value:null};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_order : admitted r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:{get 1(){return 'abc';}, get 1(){throw new Fault();}}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:{get 0(){return 'abc';}, get 1(){throw
new Fault();}}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"var src={ [Symbol.iterator]:function(){return
{next:null, return:function(){throw new Test262Error('closing');},};},}; assert.sameValue(typeof Object.fromEntries,'function'); assert.throws(TypeError,function(){Object.fromEntries(src);});"# = false := by kernel_rfl
theorem excluded_symbol : admitted r#"var src={ [Symbol.asyncIterator]:function(){return {next:null, return:function(){throw new Test262Error('closing');},};},}; assert.sameValue(typeof Object.fromEntries,'function'); assert.throws(TypeError,function(){Object.fromEntries(src);});"# = false := by kernel_rfl
theorem excluded_bad_ctor : admitted r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:{get 0(){return 'abc';}, get 1(){throw new Alien();}}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object={ [Symbol.iterator]:function(){return {next:null, return:function(){throw new Test262Error('closing');},};},}; assert.sameValue(typeof Object.fromEntries,'function'); assert.throws(TypeError,function(){Object.fromEntries(src);});"# = false := by kernel_rfl
theorem excluded_undeclared : admitted r#"var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:null};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_mutating : admitted r#"var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:null};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true; src=null;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"var src={ [Symbol.iterator]:function(){return {next:null, return:function(){throw new Test262Error('closing');},};},}; assert.sameValue(typeof Object.fromEntries,'function'); assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_alias
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_global
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_order
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_throw_line
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_return_line
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_symbol
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_bad_ctor
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_shadow
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_undeclared
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_mutating
#print axioms JsProof.Test262.EntryFailure.Boundary.excluded_suffix
end JsProof.Test262.EntryFailure.Boundary
