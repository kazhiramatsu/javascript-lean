import Test262YieldDelegateFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.YieldDelegate.lexAll
#print axioms JsProof.Test262.YieldDelegate.parse
#print axioms JsProof.Test262.YieldDelegate.Program.initial
#print axioms JsProof.Test262.YieldDelegate.Program.check
#print axioms JsProof.Test262.YieldDelegate.Program.execute
#print axioms JsProof.Test262.YieldDelegate.Phase.height
#print axioms JsProof.Test262.YieldDelegate.Phase.positive
#print axioms JsProof.Test262.YieldDelegate.Phase.smaller
#print axioms JsProof.Test262.YieldDelegate.host
#print axioms JsProof.Test262.YieldDelegate.Next.prepare
#print axioms JsProof.Test262.YieldDelegate.Next.invoke
#print axioms JsProof.Test262.YieldDelegate.Frame.lookup
#print axioms JsProof.Test262.YieldDelegate.Memory.read
#print axioms JsProof.Test262.YieldDelegate.Memory.call
#print axioms JsProof.Test262.YieldDelegate.Memory.finishBody
#print axioms JsProof.Test262.YieldDelegate.effects
#print axioms JsProof.Test262.YieldDelegate.deliver
#print axioms JsProof.Test262.YieldDelegate.Trace
#print axioms JsProof.Test262.YieldDelegate.transact
#print axioms JsProof.Test262.YieldDelegate.transact_iff
#print axioms JsProof.Test262.YieldDelegate.Trace.run
#print axioms JsProof.Test262.YieldDelegate.Trace.unique
#print axioms JsProof.Test262.YieldDelegate.drive_sound
#print axioms JsProof.Test262.YieldDelegate.perform
#print axioms JsProof.Test262.YieldDelegate.run
#print axioms JsProof.Test262.YieldDelegate.Delivery
#print axioms JsProof.Test262.YieldDelegate.Requested
#print axioms JsProof.Test262.YieldDelegate.Step
#print axioms JsProof.Test262.YieldDelegate.Ran
#print axioms JsProof.Test262.YieldDelegate.delivered
#print axioms JsProof.Test262.YieldDelegate.requested
#print axioms JsProof.Test262.YieldDelegate.allowed
#print axioms JsProof.Test262.YieldDelegate.step_sound
#print axioms JsProof.Test262.YieldDelegate.run_sound
#print axioms JsProof.Test262.YieldDelegate.execute_sound
#print axioms JsProof.Test262.YieldDelegate.success
#print axioms JsProof.Test262.YieldDelegate.Pass
#print axioms JsProof.Test262.YieldDelegate.pass
#print axioms JsProof.Test262.YieldDelegate.repack
#print axioms JsProof.Test262.YieldDelegate.Delivery.execute
#print axioms JsProof.Test262.YieldDelegate.request_iff
#print axioms JsProof.Test262.YieldDelegate.step_iff
#print axioms JsProof.Test262.YieldDelegate.run_iff
#print axioms JsProof.Test262.YieldDelegate.Ran.unique
#print axioms JsProof.Test262.YieldDelegate.check_iff
#print axioms JsProof.Test262.YieldDelegate.Trace.length
#print axioms JsProof.Test262.YieldDelegate.first_next
#print axioms JsProof.Test262.YieldDelegate.cached_next
#print axioms JsProof.Test262.YieldDelegate.throw_lookup
#print axioms JsProof.Test262.YieldDelegate.return_lookup
#print axioms JsProof.Test262.YieldDelegate.ignored_start
#print axioms JsProof.Test262.YieldDelegate.sealed
#print axioms JsProof.Test262.YieldDelegate.no_start
#print axioms JsProof.Test262.YieldDelegate.missing_return
#print axioms JsProof.Test262.YieldDelegate.missing_throw
#print axioms JsProof.Test262.YieldDelegate.close_without_method
#print axioms JsProof.Test262.YieldDelegate.close_with_method
#print axioms JsProof.Test262.YieldDelegate.close_object
#print axioms JsProof.Test262.YieldDelegate.close_primitive
#print axioms JsProof.Test262.YieldDelegate.close_throws
#print axioms JsProof.Test262.YieldDelegate.close_preserves_failure
#print axioms JsProof.Test262.YieldDelegate.delegated_object
#print axioms JsProof.Test262.YieldDelegate.same_object
#print axioms JsProof.Test262.YieldDelegate.finishing
#print axioms JsProof.Test262.YieldDelegate.final_value
#print axioms JsProof.Test262.YieldDelegate.abrupt_retains_heap
#print axioms JsProof.Test262.YieldDelegate.return_bypasses_catch
#print axioms JsProof.Test262.YieldDelegate.caught_identity
#print axioms JsProof.Test262.YieldDelegate.returning_with_cleanup
#print axioms JsProof.Test262.YieldDelegate.initialized_done
#print axioms JsProof.Test262.YieldDelegate.initialized_value

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "var q={next:function(){return {done:false};},return:function(){throw 17;}};q[Symbol.iterator]=function(){return q;};var seen;function* g(){try{yield*q;}catch(e){seen=e;}}var i=g();i.next();i.throw(23);assert.sameValue(seen,17);" = true := by kernel_rfl
example : accepted "var q={next:function(){return {done:false};},throw:function(x){return {done:true,value:x};}};q[Symbol.iterator]=function(){return q;};var got;function* g(){got=yield*q;}var i=g();i.next();i.throw(-0);assert.sameValue(got,-0);" = true := by kernel_rfl
example : accepted "var q={next:function(){return {done:false};},return:null};q[Symbol.iterator]=function(){return q;};var a=false;function* g(){try{yield*q;}finally{a=true;}}var i=g();i.next();var r=i.return(4);assert.sameValue(r.value,4);assert.sameValue(a,true);" = true := by kernel_rfl
example : accepted "var r={done:0};var q={next:function(){return r;}};q[Symbol.iterator]=function(){return q;};function* g(){yield*q;}var i=g();var a=i.next();assert.sameValue(a,r);" = true := by kernel_rfl
example : accepted "function* g(){yield*'\\ud83e\\uddea';}var i=g();var a=i.next();assert.sameValue(a.value,'\\u{1f9ea}');" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "function* g(){yield*[1];}var i=g();var r=i.next();assert.sameValue(r.value,2);" = false := by kernel_rfl
example : accepted "var q={next:function(){return {done:false};},return:function(){throw 17;}};q[Symbol.iterator]=function(){return q;};var seen;function* g(){try{yield*q;}catch(e){seen=e;}}var i=g();i.next();i.throw(23);assert.sameValue(seen,23);" = false := by kernel_rfl
example : accepted "function* g(){yield*'abc';}var i=g();assert.throws(TypeError,function(){i.next();});" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted "function* g(){yield/*\n*/*[1];}var i=g();i.next();assert.sameValue(0,0);" = false := by kernel_rfl
example : accepted "var q={get return(x){return null;}};function* g(){yield*q;}var i=g();i.next();assert.sameValue(0,0);" = false := by kernel_rfl
example : accepted "var q={next:function(){throw\n3;}};function* g(){yield*[1];}var i=g();i.next();assert.sameValue(0,0);" = false := by kernel_rfl
example : accepted "function* g(){try{yield*[1];}}var i=g();i.next();assert.sameValue(0,0);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "function* g(){yield*[1];}var i=g();assert.sameValue(i,i);" = false := by kernel_rfl
example : accepted "var q={next:function(){return\n{value:1};}};function* g(){yield*[1];}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "function* g(){yield*[1];}var i=g();i.next();assert.sameValue(1,1);extra();" = false := by kernel_rfl
example : accepted "var q={};var q;function* g(){yield*[1];}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "var Object={};function* g(){yield*[1];}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl


end Tests
end JsProof.Test262.YieldDelegate
