import Test262GeneratorControlFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.GeneratorControl.lexAll
#print axioms JsProof.Test262.GeneratorControl.parse
#print axioms JsProof.Test262.GeneratorControl.Block.compile
#print axioms JsProof.Test262.GeneratorControl.Flow.protect
#print axioms JsProof.Test262.GeneratorControl.Trace
#print axioms JsProof.Test262.GeneratorControl.drive
#print axioms JsProof.Test262.GeneratorControl.host
#print axioms JsProof.Test262.GeneratorControl.Memory.write
#print axioms JsProof.Test262.GeneratorControl.Invoked
#print axioms JsProof.Test262.GeneratorControl.Accepted
#print axioms JsProof.Test262.GeneratorControl.Step
#print axioms JsProof.Test262.GeneratorControl.Ran
#print axioms JsProof.Test262.GeneratorControl.Program.initial
#print axioms JsProof.Test262.GeneratorControl.Program.run
#print axioms JsProof.Test262.GeneratorControl.Program.check
#print axioms JsProof.Test262.GeneratorControl.Pass
#print axioms JsProof.Test262.GeneratorControl.repack
#print axioms JsProof.Test262.GeneratorControl.drive_sound
#print axioms JsProof.Test262.GeneratorControl.Trace.run
#print axioms JsProof.Test262.GeneratorControl.trace_iff
#print axioms JsProof.Test262.GeneratorControl.Trace.unique
#print axioms JsProof.Test262.GeneratorControl.Trace.suspended
#print axioms JsProof.Test262.GeneratorControl.Trace.chain
#print axioms JsProof.Test262.GeneratorControl.deferred
#print axioms JsProof.Test262.GeneratorControl.cleanup_suspended
#print axioms JsProof.Test262.GeneratorControl.cleanup_preserves
#print axioms JsProof.Test262.GeneratorControl.cleanup_replaces
#print axioms JsProof.Test262.GeneratorControl.caught
#print axioms JsProof.Test262.GeneratorControl.return_skips_catch
#print axioms JsProof.Test262.GeneratorControl.cleanup_yield
#print axioms JsProof.Test262.GeneratorControl.cleanup_next
#print axioms JsProof.Test262.GeneratorControl.cleanup_return
#print axioms JsProof.Test262.GeneratorControl.cleanup_throw
#print axioms JsProof.Test262.GeneratorControl.allowed
#print axioms JsProof.Test262.GeneratorControl.entrust
#print axioms JsProof.Test262.GeneratorControl.invoked_iff
#print axioms JsProof.Test262.GeneratorControl.accepted_iff
#print axioms JsProof.Test262.GeneratorControl.step_iff
#print axioms JsProof.Test262.GeneratorControl.execute_iff
#print axioms JsProof.Test262.GeneratorControl.Ran.unique
#print axioms JsProof.Test262.GeneratorControl.run_sound
#print axioms JsProof.Test262.GeneratorControl.check_iff
#print axioms JsProof.Test262.GeneratorControl.pass
#print axioms JsProof.Test262.GeneratorControl.saved_at_yield
#print axioms JsProof.Test262.GeneratorControl.saved_normal
#print axioms JsProof.Test262.GeneratorControl.saved_return
#print axioms JsProof.Test262.GeneratorControl.saved_throw
#print axioms JsProof.Test262.GeneratorControl.protected_yield
#print axioms JsProof.Test262.GeneratorControl.caught_yield
#print axioms JsProof.Test262.GeneratorControl.rethrow_after_cleanup
#print axioms JsProof.Test262.GeneratorControl.skip_handler
#print axioms JsProof.Test262.GeneratorControl.cleanup_wins
#print axioms JsProof.Test262.GeneratorControl.pending_reference
#print axioms JsProof.Test262.GeneratorControl.abrupt_no_write
#print axioms JsProof.Test262.GeneratorControl.normal_write
#print axioms JsProof.Test262.GeneratorControl.property_frame
#print axioms JsProof.Test262.GeneratorControl.reentry
#print axioms JsProof.Test262.GeneratorControl.caught_error
#print axioms JsProof.Test262.GeneratorControl.fresh_result
#print axioms JsProof.Test262.GeneratorControl.value_descriptor
#print axioms JsProof.Test262.GeneratorControl.done_descriptor
#print axioms JsProof.Test262.GeneratorControl.start_behavior
#print axioms JsProof.Test262.GeneratorControl.Invoked.uncaught
#print axioms JsProof.Test262.GeneratorControl.Invoked.permanent
#print axioms JsProof.Test262.GeneratorControl.Accepted.preserves
#print axioms JsProof.Test262.GeneratorControl.Accepted.exact_error
#print axioms JsProof.Test262.GeneratorControl.Step.after_throw
#print axioms JsProof.Test262.GeneratorControl.Step.permanent
#print axioms JsProof.Test262.GeneratorControl.Ran.permanent

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "function* g(){try{yield 1;}finally{yield 2;}}var i=g();i.next();var r=i.throw(new Test262Error());assert.sameValue(r.value,2);assert.throws(Test262Error,function(){i.next();});r=i.next();assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted "function* g(){try{throw new Error();}finally{yield 1;}}var i=g();i.next();var r=i.return(4);assert.sameValue(r.value,4);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted "var a={foo:1};var old=a;function* g(){a.foo=yield;}var i=g();i.next();a={foo:2};i.next(8);assert.sameValue(old.foo,8);assert.sameValue(a.foo,2);" = true := by kernel_rfl
example : accepted "var a={foo:1};function* g(){try{a.foo=yield;}finally{return 7;}}var i=g();i.next();var x=i.return(8).value;assert.sameValue(a.foo,1);assert.sameValue(x,7);" = true := by kernel_rfl
example : accepted "function E(){}function*g(){try{yield;}finally{throw new E();}}var i=g();i.next();assert.throws(E,function(){i.return(2);});" = true := by kernel_rfl
example : accepted "var e=5;function*g(){try{yield 0;}catch(e){yield e;}yield e;}var i=g();i.next();var a=i.throw(7);var b=i.next();assert.sameValue(a.value,7);assert.sameValue(b.value,5);" = true := by kernel_rfl
example : accepted "function*g(){i.throw(4);}var i=g();assert.throws(TypeError,function(){i.next();});var a=i.next();assert.sameValue(a.done,true);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "function* g(){try{yield 1;}finally{yield 2;}}var i=g();i.next();var r=i.return(9);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted "var n=0;function*g(){n+=1;}var i=g();i.return(4);assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "function E(){}function*g(){try{yield;}finally{throw new E();}}var i=g();i.next();assert.throws(Error,function(){i.return(2);});" = false := by kernel_rfl
example : accepted "var a={foo:1};function*g(){a.foo=yield;}var i=g();i.next();i.return(5);assert.sameValue(a.foo,5);" = false := by kernel_rfl
example : accepted "function*g(){try{yield;}catch(e){return 4;}}var i=g();i.next();var r=i.return(2);assert.sameValue(r.value,4);" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted "function*g(){try{yield;}}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "function*g(){throw/*\n*/4;}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "function*g(){try{}catch(e,e){yield;}}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "function*g(){yield\n8;}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "function*g(){return\n7;}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "var a={__proto__:null};function*g(){yield a;}var i=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "function*g(){yield;}var i=g();var j=g();i.next();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted "function*g(){yield;}var i=g();assert.sameValue(1,1);" = false := by kernel_rfl


end Tests
end JsProof.Test262.GeneratorControl
