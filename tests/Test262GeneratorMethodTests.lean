import Test262GeneratorMethodFacts
import Test262Reflexivity

/- Standalone synthetic controls in each required mode. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.GeneratorMethod.lexAll
#print axioms JsProof.Test262.GeneratorMethod.parse
#print axioms JsProof.Test262.GeneratorMethod.check
#print axioms JsProof.Test262.GeneratorMethod.Program.valid
#print axioms JsProof.Test262.GeneratorMethod.Program.run
#print axioms JsProof.Test262.GeneratorMethod.Program.modeOK
#print axioms JsProof.Test262.GeneratorMethod.Definition.enter
#print axioms JsProof.Test262.GeneratorMethod.Action.compile
#print axioms JsProof.Test262.GeneratorMethod.Expr.compile
#print axioms JsProof.Test262.GeneratorMethod.Frame.formal
#print axioms JsProof.Test262.GeneratorMethod.Memory.resolve
#print axioms JsProof.Test262.GeneratorMethod.Next.invoke
#print axioms JsProof.Test262.GeneratorMethod.Term.eval
#print axioms JsProof.Test262.GeneratorMethod.Initial.eval
#print axioms JsProof.Test262.GeneratorMethod.Step
#print axioms JsProof.Test262.GeneratorMethod.Ran
#print axioms JsProof.Test262.GeneratorMethod.execute
#print axioms JsProof.Test262.GeneratorMethod.drive
#print axioms JsProof.Test262.GeneratorMethod.Fire
#print axioms JsProof.Test262.GeneratorMethod.Tick
#print axioms JsProof.Test262.GeneratorMethod.Journey
#print axioms JsProof.Test262.GeneratorMethod.Resumed
#print axioms JsProof.Test262.GeneratorMethod.resume
#print axioms JsProof.Test262.GeneratorMethod.Terminal
#print axioms JsProof.Test262.GeneratorMethod.Invoked
#print axioms JsProof.Test262.GeneratorMethod.Observed
#print axioms JsProof.Test262.GeneratorMethod.Initialized
#print axioms JsProof.Test262.GeneratorMethod.Success
#print axioms JsProof.Test262.GeneratorMethod.Pass
#print axioms JsProof.Test262.GeneratorMethod.allowed
#print axioms JsProof.Test262.GeneratorMethod.Read.no_operand_after_line
#print axioms JsProof.Test262.GeneratorMethod.Read.nested_after_line
#print axioms JsProof.Test262.GeneratorMethod.parsed
#print axioms JsProof.Test262.GeneratorMethod.Reply.read
#print axioms JsProof.Test262.GeneratorMethod.Memory.resolve_path
#print axioms JsProof.Test262.GeneratorMethod.Call.lazy
#print axioms JsProof.Test262.GeneratorMethod.fire_sound
#print axioms JsProof.Test262.GeneratorMethod.Fire.run
#print axioms JsProof.Test262.GeneratorMethod.tick_iff
#print axioms JsProof.Test262.GeneratorMethod.drive_sound
#print axioms JsProof.Test262.GeneratorMethod.Journey.runs
#print axioms JsProof.Test262.GeneratorMethod.journey_iff
#print axioms JsProof.Test262.GeneratorMethod.Journey.unique
#print axioms JsProof.Test262.GeneratorMethod.resume_sound
#print axioms JsProof.Test262.GeneratorMethod.Next.invoked
#print axioms JsProof.Test262.GeneratorMethod.left
#print axioms JsProof.Test262.GeneratorMethod.Fire.terminal
#print axioms JsProof.Test262.GeneratorMethod.Tick.terminal
#print axioms JsProof.Test262.GeneratorMethod.Journey.terminal
#print axioms JsProof.Test262.GeneratorMethod.Resumed.terminal
#print axioms JsProof.Test262.GeneratorMethod.Invoked.error
#print axioms JsProof.Test262.GeneratorMethod.normal_sound
#print axioms JsProof.Test262.GeneratorMethod.Initial.eval_sound
#print axioms JsProof.Test262.GeneratorMethod.Term.eval_sound
#print axioms JsProof.Test262.GeneratorMethod.step_sound
#print axioms JsProof.Test262.GeneratorMethod.execute_sound
#print axioms JsProof.Test262.GeneratorMethod.run_sound
#print axioms JsProof.Test262.GeneratorMethod.selected
#print axioms JsProof.Test262.GeneratorMethod.success
#print axioms JsProof.Test262.GeneratorMethod.pass
#print axioms JsProof.Test262.GeneratorMethod.Memory.slot_install
#print axioms JsProof.Test262.GeneratorMethod.Memory.slot_other
#print axioms JsProof.Test262.GeneratorMethod.Memory.iterator_install
#print axioms JsProof.Test262.GeneratorMethod.Memory.iterator_other
#print axioms JsProof.Test262.GeneratorMethod.assignment_stable
#print axioms JsProof.Test262.GeneratorMethod.leave_stable
#print axioms JsProof.Test262.GeneratorMethod.Fire.stable
#print axioms JsProof.Test262.GeneratorMethod.Tick.stable
#print axioms JsProof.Test262.GeneratorMethod.Journey.stable
#print axioms JsProof.Test262.GeneratorMethod.Resumed.stable
#print axioms JsProof.Test262.GeneratorMethod.Terminal.available
#print axioms JsProof.Test262.GeneratorMethod.Terminal.error
#print axioms JsProof.Test262.GeneratorMethod.unique_active
#print axioms JsProof.Test262.GeneratorMethod.Invoked.reentered_self
#print axioms JsProof.Test262.GeneratorMethod.Invoked.clean
#print axioms JsProof.Test262.GeneratorMethod.Memory.clean_install
#print axioms JsProof.Test262.GeneratorMethod.Memory.clean_save
#print axioms JsProof.Test262.GeneratorMethod.Memory.clean_reserve
#print axioms JsProof.Test262.GeneratorMethod.Initialized.safe
#print axioms JsProof.Test262.GeneratorMethod.Observed.safe
#print axioms JsProof.Test262.GeneratorMethod.Step.safe
#print axioms JsProof.Test262.GeneratorMethod.Step.reentered_self
#print axioms JsProof.Test262.GeneratorMethod.Step.cause
#print axioms JsProof.Test262.GeneratorMethod.Ran.safe
#print axioms JsProof.Test262.GeneratorMethod.Success.safe
#print axioms JsProof.Test262.GeneratorMethod.Pass.safe
#print axioms JsProof.Test262.GeneratorMethod.ignored_first
#print axioms JsProof.Test262.GeneratorMethod.returns_sent
#print axioms JsProof.Test262.GeneratorMethod.yields_sent
#print axioms JsProof.Test262.GeneratorMethod.selects_only_one
#print axioms JsProof.Test262.GeneratorMethod.delegation_fallthrough
#print axioms JsProof.Test262.GeneratorMethod.delegation_returns
#print axioms JsProof.Test262.GeneratorMethod.counter_pauses
#print axioms JsProof.Test262.GeneratorMethod.permanent
#print axioms JsProof.Test262.GeneratorMethod.occupied
#print axioms JsProof.Test262.GeneratorMethod.first_index
#print axioms JsProof.Test262.GeneratorMethod.Frame.updated
#print axioms JsProof.Test262.GeneratorMethod.Frame.parameter_update
#print axioms JsProof.Test262.GeneratorMethod.Frame.omitted
#print axioms JsProof.Test262.GeneratorMethod.class_strict

namespace Tests

def accepted (required : Modes) (text : String) : Bool :=
  match lexAll text with
  | .error _ => false
  | .ok ts => (parse ts).any (check required)

-- Suspension, delegation and completion.
example : accepted .both "function*test(){}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){return 3;}var i=test();var r;r=i.next(8);assert.sameValue(r.value,3);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){return yield 3;}var i=test();var r;r=i.next(7);assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next(-0);assert.sameValue(r.value,-0);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){yield yield 1;}var i=test();var r;r=i.next(2);assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next(9);assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next(4);assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){yield\n3;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){yield/*\n*/4;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){yield/**/3;}var i=test();var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){return\n2;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){return/*\n*/2;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function* g(){yield 4;}function*test(){yield* \ng();}var i=test();var r;r=i.next();assert.sameValue(r.value,4);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(a){yield a+1;}var i=test(3);var r;r=i.next();assert.sameValue(r.value,4);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){i.next();}var i=test();var r;assert.throws(TypeError,function(){i.next();});r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "var Box={*test(){i.next(9);}};var i=Box.test();var r;assert.throws(TypeError,function(){i.next();});r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function* child(){return yield 2;}class Box{*test(){return yield * child();}}var i=Box.prototype.test();var r;r=i.next();assert.sameValue(r.value,2);assert.sameValue(r.done,false);r=i.next(5);assert.sameValue(r.value,5);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "var Box={*test(){(yield 0)?yield 4:yield 6;}};var i=Box.test();var r;r=i.next(7);assert.sameValue(r.value,0);assert.sameValue(r.done,false);r=i.next(true);assert.sameValue(r.value,4);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "class Box{*test(){(yield 0)?yield 4:yield 6;}}var i=Box.prototype.test();var r;r=i.next(7);assert.sameValue(r.value,0);assert.sameValue(r.done,false);r=i.next(-0);assert.sameValue(r.value,6);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "class Box{*test(x){arguments[0]=9;yield x;}}var i=Box.prototype.test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){for(var n=0;n<2;n++){yield n;}}var i=test();var r;r=i.next(4);assert.sameValue(r.value,0);assert.sameValue(r.done,false);r=i.next(4);assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){yield arguments[1];}var i=test(2);var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "var e={};function*test(){return yield;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next(e);assert.sameValue(r.value,e);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "var p=9;function*test(){yield p;}var i=test();var r;r=i.next();assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "var e;var v={};function*test(){e=yield;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);assert.sameValue(e,undefined);r=i.next(v);assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);assert.sameValue(e,v);" = true := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;var j=test();r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=j.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);r=j.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .both "function*test(){yield 3;return 4;}var i=test();var r;assert.sameValue(i.next().value,3);assert.sameValue(i.next().value,4);assert.sameValue(i.next().done,true);" = true := by kernel_rfl

-- Wrong assertions, reversed expectations and cause mismatches.
example : accepted .both "function*test(){return 3;}var i=test();var r;r=i.next();assert.sameValue(r.value,4);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield\n3;}var i=test();var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield/*\n*/4;}var i=test();var r;r=i.next();assert.sameValue(r.value,4);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){return\n2;}var i=test();var r;r=i.next();assert.sameValue(r.value,2);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){return yield;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next(7);assert.sameValue(r.value,9);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "class Box{*test(){(yield 0)?yield 4:yield 6;}}var i=Box.prototype.test();var r;r=i.next(7);assert.sameValue(r.value,0);assert.sameValue(r.done,false);r=i.next(false);assert.sameValue(r.value,4);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function* child(){return yield 2;}var Box={*test(){return yield * child();}};var i=Box.test();var r;r=i.next();assert.sameValue(r.value,2);assert.sameValue(r.done,false);r=i.next(5);assert.sameValue(r.value,100);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "class Box{*test(x){arguments[0]=9;yield x;}}var i=Box.prototype.test(3);var r;r=i.next();assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;assert.throws(TypeError,function(){i.next();});" = false := by kernel_rfl
example : accepted .both "function*test(){return;}var i=test();var r;assert.sameValue(i.next().done,false);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;assert.sameValue(i.next().value,1);assert.sameValue(i.next().done,false);" = false := by kernel_rfl
example : accepted .both "function*test(){for(var n=0;n<2;n++){yield n;}}var i=test();var r;r=i.next(4);assert.sameValue(r.value,0);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl

-- Rejected syntax, including a forbidden line break before a star.
example : accepted .both "function*test(){yield\n* f();}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){(yield\n1);}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield/*\n*/* g();}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield ?? 2;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1 ??? yield 0 : yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield = 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1+;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){try{throw\nnew Error();}catch(e){yield 3;}}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(yield){yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "class X{*constructor(){}}" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);/*" = false := by kernel_rfl
example : accepted .both "function*test(){for(var n=0;n<2;n\n++){yield n;}}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;assert.sameValue(i.next(.).done,true);" = false := by kernel_rfl

-- Outside the projection, including incidental TypeErrors.
example : accepted .both "function* h(){}" = false := by kernel_rfl
example : accepted .both "function*test(){yield eval('2');}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;i.return(3);" = false := by kernel_rfl
example : accepted .both "function*test(){yield* [1,2,3];}var i=test();var r;r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;assert.sameValue(i.throw(1).value,1);" = false := by kernel_rfl
example : accepted .both "function*test(x=0){yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(...x){yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield this;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield arguments[17];}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function* other(){yield 1;}function*test(other){yield* other();}var i=test(0);var r;r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){other.next();}var i=test();var r;assert.throws(TypeError,function(){i.next();});r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(i){i.next();}var i=test(2);var r;assert.throws(TypeError,function(){i.next();});" = false := by kernel_rfl
example : accepted .both "function*test(){return yield* test();}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){throw new TypeError();}var i=test();var r;assert.throws(TypeError,function(){i.next();});" = false := by kernel_rfl
example : accepted .both "var iter = {next(){return 3;}};function*test(){yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "var x=1;var x=2;function*test(){yield x;}var i=test();var r;r=i.next();assert.sameValue(r.value,2);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){var a=6;yield a;}var i=test();var r;r=i.next();assert.sameValue(r.value,6);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield Promise.resolve(1);}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(){yield 1;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);debugger;" = false := by kernel_rfl
example : accepted .both "function*Object(){yield 1;}var i=Object();var r;r=i.next();assert.sameValue(r.value,1);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .both "function*test(a,a){yield;}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl

-- Sloppy-only names and mapped parameters.
example : accepted .sloppy "function*test(x){arguments[0]=9;yield x;}var i=test(3);var r;r=i.next();assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .strict "function*test(x){arguments[0]=9;yield x;}var i=test(3);var r;r=i.next();assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .sloppy "var Box={*test(x){arguments[0]=9;yield x;}};var i=Box.test(3);var r;r=i.next();assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .strict "var Box={*test(x){arguments[0]=9;yield x;}};var i=Box.test(3);var r;r=i.next();assert.sameValue(r.value,9);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .sloppy "function*test(){(function yield(){});}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .strict "function*test(){(function yield(){});}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .sloppy "function*test(){function h(){yield=1;}}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .strict "function*test(){function h(){yield=1;}}var i=test();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .sloppy "function*yield(){yield;}var i=yield();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .strict "function*yield(){yield;}var i=yield();var r;r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl

-- Strict-only behavior with unlinked parameters.
example : accepted .strict "function*test(x){arguments[0]=9;yield x;}var i=test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .sloppy "function*test(x){arguments[0]=9;yield x;}var i=test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .strict "var Box={*test(x){arguments[0]=9;yield x;}};var i=Box.test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .sloppy "var Box={*test(x){arguments[0]=9;yield x;}};var i=Box.test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl
example : accepted .strict "var test=function*(x){arguments[0]=9;yield x;};var i=test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = true := by kernel_rfl
example : accepted .sloppy "var test=function*(x){arguments[0]=9;yield x;};var i=test(3);var r;r=i.next();assert.sameValue(r.value,3);assert.sameValue(r.done,false);r=i.next();assert.sameValue(r.value,undefined);assert.sameValue(r.done,true);" = false := by kernel_rfl

end Tests
end JsProof.Test262.GeneratorMethod
