import Test262ArgumentDefaultsFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArgumentDefaults.Program.check
#print axioms JsProof.Test262.ArgumentDefaults.Program.run
#print axioms JsProof.Test262.ArgumentDefaults.Program.Success
#print axioms JsProof.Test262.ArgumentDefaults.Pass
#print axioms JsProof.Test262.ArgumentDefaults.parse
#print axioms JsProof.Test262.ArgumentDefaults.lexAll
#print axioms JsProof.Test262.ArgumentDefaults.Entered
#print axioms JsProof.Test262.ArgumentDefaults.Completed
#print axioms JsProof.Test262.ArgumentDefaults.Initialized
#print axioms JsProof.Test262.ArgumentDefaults.Step
#print axioms JsProof.Test262.ArgumentDefaults.Steps
#print axioms JsProof.Test262.ArgumentDefaults.Command.checked
#print axioms JsProof.Test262.ArgumentDefaults.Init.read
#print axioms JsProof.Test262.ArgumentDefaults.Formal.resolve
#print axioms JsProof.Test262.ArgumentDefaults.Program.conditions
#print axioms JsProof.Test262.ArgumentDefaults.target_strict
#print axioms JsProof.Test262.ArgumentDefaults.parsed
#print axioms JsProof.Test262.ArgumentDefaults.initialized
#print axioms JsProof.Test262.ArgumentDefaults.Initialized.count
#print axioms JsProof.Test262.ArgumentDefaults.present
#print axioms JsProof.Test262.ArgumentDefaults.reads_actual
#print axioms JsProof.Test262.ArgumentDefaults.same_fallback
#print axioms JsProof.Test262.ArgumentDefaults.entered
#print axioms JsProof.Test262.ArgumentDefaults.Entered.unmapped
#print axioms JsProof.Test262.ArgumentDefaults.allowed
#print axioms JsProof.Test262.ArgumentDefaults.Entered.actuals
#print axioms JsProof.Test262.ArgumentDefaults.index_fresh
#print axioms JsProof.Test262.ArgumentDefaults.Entered.initial_index
#print axioms JsProof.Test262.ArgumentDefaults.Entered.initial_length
#print axioms JsProof.Test262.ArgumentDefaults.Entered.get
#print axioms JsProof.Test262.ArgumentDefaults.executed
#print axioms JsProof.Test262.ArgumentDefaults.Steps.machine
#print axioms JsProof.Test262.ArgumentDefaults.Steps.unmapped
#print axioms JsProof.Test262.ArgumentDefaults.ordinary
#print axioms JsProof.Test262.ArgumentDefaults.eval_right
#print axioms JsProof.Test262.ArgumentDefaults.compared
#print axioms JsProof.Test262.ArgumentDefaults.assigned
#print axioms JsProof.Test262.ArgumentDefaults.Step.assertion
#print axioms JsProof.Test262.ArgumentDefaults.Step.parameter
#print axioms JsProof.Test262.ArgumentDefaults.Step.index
#print axioms JsProof.Test262.ArgumentDefaults.no_links
#print axioms JsProof.Test262.ArgumentDefaults.all_safe
#print axioms JsProof.Test262.ArgumentDefaults.Entered.default_get
#print axioms JsProof.Test262.ArgumentDefaults.started
#print axioms JsProof.Test262.ArgumentDefaults.Started.delivered
#print axioms JsProof.Test262.ArgumentDefaults.no_early_body
#print axioms JsProof.Test262.ArgumentDefaults.completed
#print axioms JsProof.Test262.ArgumentDefaults.Program.success
#print axioms JsProof.Test262.ArgumentDefaults.pass
#print axioms JsProof.Test262.ArgumentDefaults.binding_here
#print axioms JsProof.Test262.ArgumentDefaults.binding_other
#print axioms JsProof.Test262.ArgumentDefaults.skipped
#print axioms JsProof.Test262.ArgumentDefaults.installed
#print axioms JsProof.Test262.ArgumentDefaults.Entered.parameter
#print axioms JsProof.Test262.ArgumentDefaults.Entered.argument_object
#print axioms JsProof.Test262.ArgumentDefaults.Completed.entered
#print axioms JsProof.Test262.ArgumentDefaults.Completed.unmapped
#print axioms JsProof.Test262.ArgumentDefaults.Completed.identity
#print axioms JsProof.Test262.ArgumentDefaults.Completed.counted
#print axioms JsProof.Test262.ArgumentDefaults.Pass.effects

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);assert.sameValue(arguments[0],undefined);assert.sameValue(arguments.length,1);calls=calls+1;}invoke(undefined);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;class C{run(x=4){assert.sameValue(x,null);assert.sameValue(arguments[0],null);calls=calls+1;}}C.prototype.run(null);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;var C=class {static run(x=arguments[1],y=arguments.length){assert.sameValue(x,undefined);assert.sameValue(y,2);calls=calls+1;}};C.run(undefined,undefined);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;var invoke={run(x=arguments[7],y=0){assert.sameValue(x,undefined);arguments[7]=9;x=2;assert.sameValue(arguments[7],9);assert.sameValue(arguments.length,0);calls=calls+1;}};invoke.run();assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;var C=class {*run(x=arguments[2],y=arguments[0]){assert.sameValue(x,'text');assert.sameValue(y,false);calls=calls+1;}};C.prototype.run(undefined,false,'text').next();assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;var invoke;invoke=function*(x=0){assert.sameValue(x,-0);assert.sameValue(arguments[0],-0);calls=calls+1;};invoke(-0).next();assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;class C{static run(x=0){assert.sameValue(x,NaN);assert.sameValue(arguments[0],NaN);calls=calls+1;}}C.run(NaN);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;var invoke={*run(x=4,y=5,){assert.sameValue(x,0);assert.sameValue(y,5);assert.sameValue(arguments.length,1);calls=calls+1;}};invoke.run(0,).next();assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;function invoke(x,y=1){arguments[0]=2;assert.sameValue(x,6);x=3;assert.sameValue(arguments[0],2);assert.sameValue(x,3);calls=calls+1;}invoke(6);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;function invoke(x=arguments[1]){arguments[1]='discard';assert.sameValue(x,'\\uD800');calls=calls+1;}invoke(undefined,'\\uD800');assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;function invoke(x=arguments.length){assert.sameValue(x,1);arguments[1]=true;assert.sameValue(arguments.length,3);calls=calls+1;}invoke(1,2,3);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;function invoke(x=arguments[1],y=8){assert.sameValue(x,undefined);assert.sameValue(y,8);calls=calls+1;}invoke(undefined,undefined);assert.sameValue(calls,1);" = true := by kernel_rfl
example : accepted "var calls=0;var invoke;invoke=function(x=0){assert.sameValue(x,false);calls=calls+1;};invoke(false);assert.sameValue(calls,1);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,0);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(arguments[0],4);calls=calls+1;}invoke(undefined);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke(null);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke(0);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke(NaN);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,0);calls=calls+1;}invoke(-0);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=arguments[1],y=8){assert.sameValue(x,8);calls=calls+1;}invoke(undefined,undefined);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x,y=1){arguments[0]=9;assert.sameValue(x,9);calls=calls+1;}invoke(4);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;var invoke={*run(x=1){x=4;assert.sameValue(arguments[0],4);calls=calls+1;}};invoke.run(2).next();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function* invoke(x=1){arguments[7]=9;assert.sameValue(arguments.length,8);calls=calls+1;}invoke().next();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;class C{run(x=1){arguments[0]=4;assert.sameValue(x,4);calls=calls+1;}}C.prototype.run();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function* invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;class C{*run(x=4){assert.sameValue(x,4);calls=calls+1;}}C.prototype.run();assert.sameValue(calls,1);" = false := by kernel_rfl

-- Duplicate formals, invalid writes and forbidden directives in non-simple bodies.
example : accepted "var calls=0;function invoke(x,x=1){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=1,x=2){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=1,,y){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=1){assert.sameValue(x,4);calls=calls+1;}invoke(,2);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){'use strict';assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){arguments[]=1;assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){arguments[0]=;assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls++1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var calls=0;function invoke(x){assert.sameValue(x,3);calls=calls+1;}invoke(3);assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=arguments[8]){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(arguments=4){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4,calls=0){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=y,y=5){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;class C{run(x=4){assert.sameValue(x,4);calls=calls+1;}}C.run();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;var invoke={run(x=4){assert.sameValue(x,4);calls=calls+1;}};invoke.prototype.run();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(missing,4);calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);arguments.length=0;calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);arguments=1;calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}var other=0;invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke();assert.sameValue(calls,1);throw 0;" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){calls=calls+1;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+2;}invoke();assert.sameValue(calls,1);" = false := by kernel_rfl
example : accepted "var calls=0;function invoke(x=4){assert.sameValue(x,4);calls=calls+1;}invoke().next();assert.sameValue(calls,1);" = false := by kernel_rfl

def states (body : String) (strict : Bool) : Option (Option Descriptor × Option Descriptor × Option Val) := do
  let .ok ts := lexAll body | none
  let p ← parse ts
  let r ← p.run strict
  return (slot r.entry (Assign.indexKey 0),slot r.final (Assign.indexKey 0),
    DescriptorScripts.lookup r.final.heap "x")

example : states "var n=0;function f(x=2){assert.sameValue(x,2);arguments[0]=8;n=n+1;}f();assert.sameValue(n,1);" false =
    some (none,some (.fresh (ArgumentDefaults.number 8)),some (ArgumentDefaults.number 2)) := by kernel_rfl

example : states "var n=0;function* f(x=2){assert.sameValue(x,2);x=7;n=n+1;}f(undefined).next();assert.sameValue(n,1);" true =
    some (some (.fresh .undef),some (.fresh .undef),some (ArgumentDefaults.number 7)) := by kernel_rfl

end Tests
end JsProof.Test262.ArgumentDefaults
