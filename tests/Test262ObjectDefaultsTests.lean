import Test262ObjectDefaultsFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ObjectDefaults
open Values
open Defaults (Item Input Initializer Formal Callee Call Action Post Globals
  Env Status Expected Event Bound Chosen Ran Delivered Launch Completes
  Started Checked splitBind actuals lookup)

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ObjectDefaults.Program.check
#print axioms JsProof.Test262.ObjectDefaults.Program.run
#print axioms JsProof.Test262.ObjectDefaults.Program.Success
#print axioms JsProof.Test262.ObjectDefaults.Pass
#print axioms JsProof.Test262.ObjectDefaults.parse
#print axioms JsProof.Test262.ObjectDefaults.lexAll
#print axioms JsProof.Test262.ObjectDefaults.Keeps
#print axioms JsProof.Test262.ObjectDefaults.Executed
#print axioms JsProof.Test262.ObjectDefaults.path
#print axioms JsProof.Test262.ObjectDefaults.deferred
#print axioms JsProof.Test262.ObjectDefaults.fresh
#print axioms JsProof.Test262.ObjectDefaults.Program.new_identity
#print axioms JsProof.Test262.ObjectDefaults.Program.globals
#print axioms JsProof.Test262.ObjectDefaults.installed_here
#print axioms JsProof.Test262.ObjectDefaults.installed_other
#print axioms JsProof.Test262.ObjectDefaults.argument_read
#print axioms JsProof.Test262.ObjectDefaults.parameter_tdz
#print axioms JsProof.Test262.ObjectDefaults.parsed
#print axioms JsProof.Test262.ObjectDefaults.alias_distinct
#print axioms JsProof.Test262.ObjectDefaults.preserved_write
#print axioms JsProof.Test262.ObjectDefaults.preserved_bump
#print axioms JsProof.Test262.ObjectDefaults.preserved_initializer
#print axioms JsProof.Test262.ObjectDefaults.preserved_choice
#print axioms JsProof.Test262.ObjectDefaults.preserved_formals
#print axioms JsProof.Test262.ObjectDefaults.preserved_body
#print axioms JsProof.Test262.ObjectDefaults.preserved_launch
#print axioms JsProof.Test262.ObjectDefaults.preserved_call
#print axioms JsProof.Test262.ObjectDefaults.supplied_holder
#print axioms JsProof.Test262.ObjectDefaults.executed
#print axioms JsProof.Test262.ObjectDefaults.Executed.completed
#print axioms JsProof.Test262.ObjectDefaults.Program.success
#print axioms JsProof.Test262.ObjectDefaults.pass
#print axioms JsProof.Test262.ObjectDefaults.visible
#print axioms JsProof.Test262.ObjectDefaults.Executed.argument
#print axioms JsProof.Test262.ObjectDefaults.Executed.early
#print axioms JsProof.Test262.ObjectDefaults.Executed.paused
#print axioms JsProof.Test262.ObjectDefaults.Executed.resumed

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box,box){assert.sameValue(x,box);calls+=1;}};assert.throws(ReferenceError,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=(function(){throw new Test262Error();}())){assert.sameValue(x,box);calls+=1;}};assert.throws(Test262Error,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=calls+=1){calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe().next();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x,y=x,z=y,){assert.sameValue(x,z);assert.sameValue(y,box);calls+=1;}};box.observe(box,);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,1);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(box,extra=box){assert.sameValue(extra,other);calls+=1;}};box.observe(other);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,1);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(box){box+=1;assert.sameValue(box,3);calls+=1;}};box.observe(2);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,1);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(box=box){assert.sameValue(x,box);calls+=1;}};assert.throws(ReferenceError,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box=0;var calls=0;var box={observe(x,y,){assert.sameValue(x,y);calls+=1;}};box.observe(box,box,);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,2);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=(function(){throw new Test262Error();}())){assert.sameValue(x,box);calls+=1;}};box.observe(box);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x,y=0,){assert.sameValue(x,box);assert.sameValue(y,0);calls = calls + 1;}};box.observe(box,void 0,);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,1);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=calls+=1,y=x){assert.sameValue(y,1);}};box.observe(undefined);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=0){assert.sameValue(x,NaN);calls+=1;}};box.observe(NaN);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x,y,){assert.sameValue(x,false);assert.sameValue(y,null);calls+=1;}};box.observe(false,null,).next();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,2);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe(other);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,1);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(box=box){assert.sameValue(x,box);calls+=1;}};assert.throws(Test262Error,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=calls+=1){calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe(false);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(box,other);}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box,box){assert.sameValue(x,box);calls+=1;}};assert.throws(Test262Error,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=(function(){throw new Test262Error();}())){assert.sameValue(x,box);calls+=1;}};assert.throws(ReferenceError,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=calls+=1){calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl

-- Duplicate formals, invalid argument lists and line terminators after throw.
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=(function(){throw\nnew Test262Error();}())){assert.sameValue(x,box);calls+=1;}};assert.throws(Test262Error,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=(function(){throw/*\u2028*/new Test262Error();}())){assert.sameValue(x,box);calls+=1;}};assert.throws(Test262Error,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x,x){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box,x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x,,y){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe(box,,other);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(...x,){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){'use strict';calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=1){'use strict';calls+=1;}};box.observe().next();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var box=box.observe;assert.sameValue(calls,1);assert.sameValue(box.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var other=box.observe;assert.sameValue(calls,1);assert.sameValue(other.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var calls=box.observe;assert.sameValue(calls,1);assert.sameValue(calls.length,0);" = false := by kernel_rfl
example : accepted "var box={};var box={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var Object={observe(x=box){assert.sameValue(x,box);calls+=1;}};Object.observe();var saved=Object.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={__proto__(x=box){assert.sameValue(x,box);calls+=1;}};box.__proto__();var saved=box.__proto__;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={constructor(x=box){assert.sameValue(x,box);calls+=1;}};box.constructor();var saved=box.constructor;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){this.a=3;calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){box+=1;calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={*observe(x=box){yield x;calls+=1;}};box.observe().next();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=missing){assert.sameValue(x,box);calls+=1;}};assert.throws(ReferenceError,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};other.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=other.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(box.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe().next();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={x:0,observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" = false := by kernel_rfl
example : accepted "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);more();" = false := by kernel_rfl

def observe (text : String) : Option (List Event) := do
  let .ok tokens := lexAll text | none
  let p ← parse tokens
  p.run

def count (n : Nat) : Event := .same (.primitive (.number (.ofNat n)))

theorem rebind : observe
    "var box={};var other={};var calls=0;var box={observe(x=box){assert.sameValue(x,box);calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" =
    some [.same (.object tag),count 1,count 0] := by kernel_rfl

theorem tdz : observe
    "var box={};var other={};var calls=0;var box={observe(x=box,box){assert.sameValue(x,box);calls+=1;}};assert.throws(ReferenceError,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" =
    some [.caught .reference,count 0,count 0] := by kernel_rfl

theorem eager : observe
    "var box={};var other={};var calls=0;var box={*observe(x=(function(){throw new Test262Error();}())){assert.sameValue(x,box);calls+=1;}};assert.throws(Test262Error,function(){box.observe();});var saved=box.observe;assert.sameValue(calls,0);assert.sameValue(saved.length,0);" =
    some [.caught .harness,count 0,count 0] := by kernel_rfl

theorem suspended : observe
    "var box={};var other={};var calls=0;var box={*observe(x=calls+=1){calls+=1;}};box.observe();var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,0);" =
    some [count 1,count 0] := by kernel_rfl

theorem shadow : observe
    "var box={};var other={};var calls=0;var box={observe(box,extra=box){assert.sameValue(extra,other);calls+=1;}};box.observe(other);var saved=box.observe;assert.sameValue(calls,1);assert.sameValue(saved.length,1);" =
    some [.same (.object "other"),count 1,count 1] := by kernel_rfl

#print axioms JsProof.Test262.ObjectDefaults.Tests.rebind
#print axioms JsProof.Test262.ObjectDefaults.Tests.tdz
#print axioms JsProof.Test262.ObjectDefaults.Tests.eager
#print axioms JsProof.Test262.ObjectDefaults.Tests.suspended
#print axioms JsProof.Test262.ObjectDefaults.Tests.shadow

end Tests
end JsProof.Test262.ObjectDefaults
