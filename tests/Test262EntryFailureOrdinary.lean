import Test262EntryFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryFailure.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← EntryFailure.parse ts
  return EntryFailure.check m helper p

theorem null_next : checked .both false r#"var src={ [Symbol.iterator]:function(){return {next:null, return:function(){throw new Test262Error('closing');},};},}; assert.sameValue(typeof Object.fromEntries,'function'); assert.throws(TypeError,function(){Object.fromEntries(src);});"# = some true := by kernel_rfl
theorem null_item : checked .both false r#"var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:null};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = some true := by kernel_rfl
theorem getter_one : checked .both false r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:{get 0(){return 'abc';}, get 1(){throw new Fault();}}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = some true := by kernel_rfl
theorem first_abrupt : checked .both false r#"function Fault(){} var src={ [Symbol.iterator]:function(){return {next:function(){return {done:false,value:{get '0'(){throw new Fault();}}};}, return:function(){throw new Test262Error('closing');},};},}; assert.throws(Fault,function(){Object.fromEntries(src);});"# = some true := by kernel_rfl
theorem coercion : checked .both false r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){var ran=false; return {next:function(){if(ran){throw new Test262Error('twice');} ran=true; return {done:false,value:{0:{toString:function(){throw new Fault();}}}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(seen,'visited');"# = some true := by kernel_rfl
theorem bad_done : checked .both false r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){return {next:function(){return {get done(){throw new Fault();}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(!seen,'visited');"# = some true := by kernel_rfl
theorem bad_value : checked .both false r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){return {next:function(){return {done:false,get value(){throw new Fault();}};}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(!seen,'visited');"# = some true := by kernel_rfl
theorem open_step : checked .both false r#"function Fault(){} var seen=false; var src={ [Symbol.iterator]:function(){return {next:function(){throw new Fault();}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(Fault,function(){Object.fromEntries(src);}); assert(!seen,'visited');"# = some true := by kernel_rfl

theorem primitive_result : checked .both false r#"var seen=false; var src={ [Symbol.iterator]:function(){return {next:function(){return 'bad';}, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(!seen,'visited');"# = some true := by kernel_rfl
theorem missing_next : checked .both false r#"var seen=false; var src={ [Symbol.iterator]:function(){return {next:null, return:function(){if(seen){throw new Test262Error('twice');} seen=true;},};},}; assert.throws(TypeError,function(){Object.fromEntries(src);}); assert(!seen,'visited');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EntryFailure.Ordinary.primitive_result
#print axioms JsProof.Test262.EntryFailure.Ordinary.missing_next
#print axioms JsProof.Test262.EntryFailure.Ordinary.null_next
#print axioms JsProof.Test262.EntryFailure.Ordinary.null_item
#print axioms JsProof.Test262.EntryFailure.Ordinary.getter_one
#print axioms JsProof.Test262.EntryFailure.Ordinary.first_abrupt
#print axioms JsProof.Test262.EntryFailure.Ordinary.coercion
#print axioms JsProof.Test262.EntryFailure.Ordinary.bad_done
#print axioms JsProof.Test262.EntryFailure.Ordinary.bad_value
#print axioms JsProof.Test262.EntryFailure.Ordinary.open_step
end JsProof.Test262.EntryFailure.Ordinary
