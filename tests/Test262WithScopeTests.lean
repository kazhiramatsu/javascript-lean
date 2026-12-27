import Test262WithScopeFacts
import Test262Reflexivity

/-!
Synthetic source checks and trust audit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.WithScope.lexAll
#print axioms JsProof.Test262.WithScope.parse
#print axioms JsProof.Test262.WithScope.Read.condition
#print axioms JsProof.Test262.WithScope.Read.command
#print axioms JsProof.Test262.WithScope.Read.block
#print axioms JsProof.Test262.WithScope.Read.probe
#print axioms JsProof.Test262.WithScope.Stmt.vars
#print axioms JsProof.Test262.WithScope.Stmt.functions
#print axioms JsProof.Test262.WithScope.Cells.find
#print axioms JsProof.Test262.WithScope.Cells.reserve
#print axioms JsProof.Test262.WithScope.Cells.put
#print axioms JsProof.Test262.WithScope.Cells.erase
#print axioms JsProof.Test262.WithScope.World.record
#print axioms JsProof.Test262.WithScope.World.write
#print axioms JsProof.Test262.WithScope.World.resolve
#print axioms JsProof.Test262.WithScope.World.read
#print axioms JsProof.Test262.WithScope.World.place
#print axioms JsProof.Test262.WithScope.World.target
#print axioms JsProof.Test262.WithScope.World.delete
#print axioms JsProof.Test262.WithScope.World.close
#print axioms JsProof.Test262.WithScope.World.entries
#print axioms JsProof.Test262.WithScope.strictEqual
#print axioms JsProof.Test262.WithScope.Program.initial
#print axioms JsProof.Test262.WithScope.receiver
#print axioms JsProof.Test262.WithScope.activate
#print axioms JsProof.Test262.WithScope.namedCall
#print axioms JsProof.Test262.WithScope.enumerate
#print axioms JsProof.Test262.WithScope.resumeLoop
#print axioms JsProof.Test262.WithScope.resume
#print axioms JsProof.Test262.WithScope.assign
#print axioms JsProof.Test262.WithScope.observe
#print axioms JsProof.Test262.WithScope.probe
#print axioms JsProof.Test262.WithScope.dispatch
#print axioms JsProof.Test262.WithScope.step
#print axioms JsProof.Test262.WithScope.execute
#print axioms JsProof.Test262.WithScope.Step
#print axioms JsProof.Test262.WithScope.Ran
#print axioms JsProof.Test262.WithScope.Program.run
#print axioms JsProof.Test262.WithScope.Program.check
#print axioms JsProof.Test262.WithScope.Pass
#print axioms JsProof.Test262.WithScope.vars_after_raise
#print axioms JsProof.Test262.WithScope.vars_after_return
#print axioms JsProof.Test262.WithScope.vars_in_with
#print axioms JsProof.Test262.WithScope.closure_boundary
#print axioms JsProof.Test262.WithScope.Machine.done_iff
#print axioms JsProof.Test262.WithScope.Step.active
#print axioms JsProof.Test262.WithScope.Step.unique
#print axioms JsProof.Test262.WithScope.Ran.unique
#print axioms JsProof.Test262.WithScope.halted
#print axioms JsProof.Test262.WithScope.execute_sound
#print axioms JsProof.Test262.WithScope.execute_more
#print axioms JsProof.Test262.WithScope.ran_iff
#print axioms JsProof.Test262.WithScope.checked
#print axioms JsProof.Test262.WithScope.check_iff
#print axioms JsProof.Test262.WithScope.pass
#print axioms JsProof.Test262.WithScope.no_strict
#print axioms JsProof.Test262.WithScope.Cells.self
#print axioms JsProof.Test262.WithScope.Cells.other
#print axioms JsProof.Test262.WithScope.Cells.fresh
#print axioms JsProof.Test262.WithScope.Cells.preserve
#print axioms JsProof.Test262.WithScope.Cells.stable
#print axioms JsProof.Test262.WithScope.Cells.declared
#print axioms JsProof.Test262.WithScope.var_binding
#print axioms JsProof.Test262.WithScope.first_frame
#print axioms JsProof.Test262.WithScope.outer_frame
#print axioms JsProof.Test262.WithScope.var_initializer
#print axioms JsProof.Test262.WithScope.with_preserves_this
#print axioms JsProof.Test262.WithScope.absent_creates_global
#print axioms JsProof.Test262.WithScope.entered
#print axioms JsProof.Test262.WithScope.ordinary_receiver
#print axioms JsProof.Test262.WithScope.close_captures
#print axioms JsProof.Test262.WithScope.call_environment
#print axioms JsProof.Test262.WithScope.resumed
#print axioms JsProof.Test262.WithScope.throw_skips
#print axioms JsProof.Test262.WithScope.return_skips
#print axioms JsProof.Test262.WithScope.break_skips
#print axioms JsProof.Test262.WithScope.caught_after_unwind
#print axioms JsProof.Test262.WithScope.throw_across_call
#print axioms JsProof.Test262.WithScope.new_primitive
#print axioms JsProof.Test262.WithScope.new_object
#print axioms JsProof.Test262.WithScope.structural_edit
#print axioms JsProof.Test262.WithScope.break_does_not_advance
#print axioms JsProof.Test262.WithScope.probe_iff
#print axioms JsProof.Test262.WithScope.failed_test
#print axioms JsProof.Test262.WithScope.same_nan

namespace Tests

def accepts (body : String) (budget : Nat := 1536) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.checkAt budget)

-- Declaration instantiation and initializer resolution use different records.
def initializedSlots : Option (V × Bool × V × Bool) := do
  let .ok ts := lexAll "var o={foo:42};with(o){var foo=\"set in with\";}assert.sameValue(o.foo,\"set in with\",\"o.foo\");" | none
  let p ← parse ts
  guard p.check
  let w ← p.run 1536
  let binding ← Cells.find w.global "foo"
  let .object i ← Cells.read w.global "o" | none
  let obj ← w.record i
  let prop ← Cells.find obj.cells "foo"
  return (binding.value, binding.configurable, prop.value, prop.configurable)

theorem initializer_targets_object :
    initializedSlots = some (.undef, false, str "set in with", true) := by kernel_rfl

#print axioms JsProof.Test262.WithScope.Tests.initializer_targets_object

-- Complete ordinary Scripts.
example : accepts "var o={x:1};with(o){var x=8;}assert.sameValue(x,undefined);assert.sameValue(o.x,8);" = true := by kernel_rfl
example : accepts "var o={x:1};with(o){x=2;this.x=3;}assert.sameValue(x,3);assert.sameValue(o.x,2);" = true := by kernel_rfl
example : accepts "var x=3;var o={x:1};with(o){var f=function(){return x;};}var a=f();assert.sameValue(a,1);" = true := by kernel_rfl
example : accepts "var x=3;var o={x:1};var f=function(){return x;};with(o){var a=f();}assert.sameValue(a,3);" = true := by kernel_rfl
example : accepts "var o={x:1};var r=0;try{with(o){x=3;throw x;x=4;}}catch(e){r=e;}assert.sameValue(r,3);assert.sameValue(o.x,3);" = true := by kernel_rfl
example : accepts "var a={x:1};var b={x:2};with(a){with(b){x=4;}}assert.sameValue(a.x,1);assert.sameValue(b.x,4);" = true := by kernel_rfl
example : accepts "var o={x:4};with(o){do{break;var y=2;}while(false);}assert.sameValue(y,undefined);" = true := by kernel_rfl
example : accepts "var o={x:1};with(o){var r=delete x;}assert.sameValue(r,true);assert.sameValue(o.x,undefined);" = true := by kernel_rfl
example : accepts "var x=1;var o={};with(o){var r=delete x;}assert.sameValue(r,false);assert.sameValue(x,1);" = true := by kernel_rfl
example : accepts "this.x=2;var o={};with(o){var r=delete x;}assert.sameValue(r,true);try{x;throw new Test262Error('live');}catch(e){}" = true := by kernel_rfl
example : accepts "var o={x:2};with(o){var a=f();}function f(){return x;var x=0;}assert.sameValue(a,undefined);" = true := by kernel_rfl
example : accepts "var o={x:2};with(o){var a=(function f(){return x;})();}assert.sameValue(a,2);" = true := by kernel_rfl
example : accepts "var o={x:2};with(o){var f=function(){this.r=x;return 9;};var a=new f();}assert.sameValue(a.r,2);" = true := by kernel_rfl
example : accepts "var o={f:1};with(o){var f=function(){this.x=2;};f();}assert.sameValue(o.x,2);" = true := by kernel_rfl
example : accepts "var o={a:1,b:2};with(o){for(var k in o){if(k==='a'){a=4;}}}assert.sameValue(o.a,4);" = true := by kernel_rfl
example : accepts "var o={x:1};with(o){x=NaN;}if(o.x===o.x){throw new Test262Error('NaN');}assert.sameValue(o.x,NaN);" = true := by kernel_rfl
example : accepts "var o={x:1};with(o){x=-0;}if(o.x!==0){throw new Test262Error('zero');}assert.sameValue(o.x,-0);" = true := by kernel_rfl
example : accepts "var o={NaN:1,Infinity:2};with(o){var x=NaN;var y=Infinity;}assert.sameValue(x,1);assert.sameValue(y,2);" = true := by kernel_rfl

-- A false observation prevents acceptance.
example : accepts "var x=1;var o={x:2};with(o){x=5;}assert.sameValue(x,5);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){var x=2;}assert.sameValue(x,2);" = false := by kernel_rfl
example : accepts "var o={};with(o){var x=1;}assert.sameValue(o.x,1);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){x=-0;}assert.sameValue(o.x,0);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){x=NaN;}if(o.x!==o.x){throw new Test262Error('NaN');}" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){var r=delete x;}assert.sameValue(o.x,1);" = false := by kernel_rfl
example : accepts "var o={x:1};try{with(o){throw x;x=7;}}catch(e){var r=e;}assert.sameValue(o.x,7);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){x=2;}assert.sameValue(o.x,0);assert.sameValue(o.x,2);" = false := by kernel_rfl

-- Malformed syntax and invalid abrupt completion contexts.
example : accepts "'use strict';var o={};with(o){var x=1;}assert.sameValue(x,1);" = false := by kernel_rfl
example : accepts "var o={};with(o){break;}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepts "var o={};with(o){return x;}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepts "var o={};with(o){throw/*\n*/1;}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepts "var o={};with(o){do{var f=function(){break;};}while(false);}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepts "var o={} with(o){var x=1;}assert.sameValue(x,1);" = false := by kernel_rfl

-- Conservative exclusions and checks beyond the harness.
example : accepts "var o={x:1};with(o){var f=function(){return\nx;};}var result=f();assert.sameValue(result,undefined);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){var f=function(){return/*\n*/x;};}var result=f();assert.sameValue(result,1);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){var x=1;}try{x;throw new Test262Error('live');}catch(e){}" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){x=3;}assert.sameValue(o.x,3);void 0;" = false := by kernel_rfl
example : accepts "var o={x:1};var assert=1;with(o){x=2;}assert.sameValue(o.x,2);" = false := by kernel_rfl
example : accepts "var o={__proto__:1};with(o){var x=1;}assert.sameValue(x,1);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){x=2;}" = false := by kernel_rfl
example : accepts "var o={x:1};assert.sameValue(o.x,1);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){for(var k in o){var r=delete x;}}assert.sameValue(o.x,undefined);" = false := by kernel_rfl
example : accepts "var o={x:1};with(o){var f=function(){return x;}\n(function(){return x;})();}assert.sameValue(o.x,1);" = false := by kernel_rfl

-- A small budget cannot certify a partial execution.
example : accepts "var o={x:1};with(o){var x=8;}assert.sameValue(x,undefined);assert.sameValue(o.x,8);" 1 = false := by kernel_rfl

end Tests
end JsProof.Test262.WithScope
