import Test262EqualityHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EqualityHook.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def relay := "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};"
def record := "var y={};var callCount=0;var thisVal,args;y[Symbol.toPrimitive]=function(){callCount+=1;thisVal=this;args=arguments;};"
def hinted (expect : String) :=
  "let count=0;let obj={[Symbol.toPrimitive](hint){count+=1;assert.sameValue(hint,'" ++ expect ++ "');return 1;}};"

theorem member : test (relay ++ "retVal=57;assert.sameValue(57==y,true);") = true := by kernel_rfl
theorem reverse : test (relay ++ "retVal='17';assert.sameValue(y==17,true);") = true := by kernel_rfl
theorem symbolic : test (relay ++ "retVal=Symbol.toPrimitive;assert.sameValue(y==Symbol.toPrimitive,true);") = true := by kernel_rfl
theorem num_text : test (relay ++ "retVal='test';assert.sameValue(0==y,false);") = true := by kernel_rfl
theorem fresh : test (relay ++ "retVal=new String();assert.throws(TypeError,function(){1==y;});retVal=new Number();assert.throws(TypeError,function(){y==2;});") = true := by kernel_rfl
theorem capture : test (record ++ "1==y;assert.sameValue(callCount,1);assert.sameValue(thisVal,y);assert.sameValue(args.length,1);assert.sameValue(args[0],'default');") = true := by kernel_rfl
theorem throwing : test "var y={};y[Symbol.toPrimitive]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){y=='q';});" = true := by kernel_rfl
theorem get : test "var y=Object.defineProperty({},Symbol.toPrimitive,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){false==y;});" = true := by kernel_rfl
theorem twice : test (hinted "default" ++ "assert.sameValue(obj==false,false);assert.sameValue(true==obj,true);assert.sameValue(count,2);") = true := by kernel_rfl
theorem wrong_hint : test (hinted "number" ++ "assert.sameValue(obj==false,false);") = false := by kernel_rfl
theorem hidden_failure : test (hinted "other" ++ "assert.throws(Test262Error,function(){obj==1;});") = false := by kernel_rfl
theorem wrong_error : test (relay ++ "retVal={};assert.throws(Test262Error,function(){1==y;});") = false := by kernel_rfl
theorem value_not_object : test (relay ++ "retVal=1;assert.throws(TypeError,function(){1==y;});") = false := by kernel_rfl
theorem no_calls : test (record ++ "assert.sameValue(callCount,0);") = false := by kernel_rfl
theorem wrong_count : test (record ++ "0==y;y=='';assert.sameValue(callCount,1);") = false := by kernel_rfl
theorem wrong_index : test (record ++ "0==y;assert.sameValue(args[1],'default');") = false := by kernel_rfl
theorem strict : test (relay ++ "retVal=1;assert.sameValue(1===y,false);") = false := by kernel_rfl
theorem restricted : test "var y={};y[Symbol.toPrimitive]=function(){throw\nnew Test262Error();};assert.throws(Test262Error,function(){2==y;});" = false := by kernel_rfl
theorem wrong_key : test "var y={};var retVal;y[Symbol.iterator]=function(){return retVal;};retVal=1;assert.sameValue(1==y,true);" = false := by kernel_rfl
theorem extra_arg : test (relay ++ "retVal=1;assert.sameValue(1==y,true,'',1);") = false := by kernel_rfl
theorem tail : test (relay ++ "retVal=1;assert.sameValue(1==y,true);x();") = false := by kernel_rfl


end JsProof.Test262.EqualityHook.Tests

#print axioms JsProof.Test262.EqualityHook.symbol
#print axioms JsProof.Test262.EqualityHook.hookKey
#print axioms JsProof.Test262.EqualityHook.target
#print axioms JsProof.Test262.EqualityHook.function
#print axioms JsProof.Test262.EqualityHook.error
#print axioms JsProof.Test262.EqualityHook.blank
#print axioms JsProof.Test262.EqualityHook.well_known
#print axioms JsProof.Test262.EqualityHook.Body
#print axioms JsProof.Test262.EqualityHook.Body.descriptor
#print axioms JsProof.Test262.EqualityHook.Event
#print axioms JsProof.Test262.EqualityHook.State
#print axioms JsProof.Test262.EqualityHook.World
#print axioms JsProof.Test262.EqualityHook.Outcome
#print axioms JsProof.Test262.EqualityHook.base
#print axioms JsProof.Test262.EqualityHook.start
#print axioms JsProof.Test262.EqualityHook.Rig
#print axioms JsProof.Test262.EqualityHook.ready
#print axioms JsProof.Test262.EqualityHook.method_assignment
#print axioms JsProof.Test262.EqualityHook.setup_method
#print axioms JsProof.Test262.EqualityHook.setup_getter
#print axioms JsProof.Test262.EqualityHook.World.push
#print axioms JsProof.Test262.EqualityHook.fail
#print axioms JsProof.Test262.EqualityHook.getter
#print axioms JsProof.Test262.EqualityHook.capture
#print axioms JsProof.Test262.EqualityHook.defaultArg
#print axioms JsProof.Test262.EqualityHook.spelling
#print axioms JsProof.Test262.EqualityHook.method
#print axioms JsProof.Test262.EqualityHook.ops
#print axioms JsProof.Test262.EqualityHook.observed
#print axioms JsProof.Test262.EqualityHook.convert
#print axioms JsProof.Test262.EqualityHook.convert_iff
#print axioms JsProof.Test262.EqualityHook.read_own
#print axioms JsProof.Test262.EqualityHook.method_read
#print axioms JsProof.Test262.EqualityHook.getter_throws
#print axioms JsProof.Test262.EqualityHook.actual
#print axioms JsProof.Test262.EqualityHook.precise
#print axioms JsProof.Test262.EqualityHook.getter_effect
#print axioms JsProof.Test262.EqualityHook.throw_effect
#print axioms JsProof.Test262.EqualityHook.returned_object
#print axioms JsProof.Test262.EqualityHook.primitive
#print axioms JsProof.Test262.EqualityHook.expected_hint
#print axioms JsProof.Test262.EqualityHook.argumentsObject
#print axioms JsProof.Test262.EqualityHook.recorded
#print axioms JsProof.Test262.EqualityHook.Atom
#print axioms JsProof.Test262.EqualityHook.Atom.value
#print axioms JsProof.Test262.EqualityHook.Atom.normalized
#print axioms JsProof.Test262.EqualityHook.before_object
#print axioms JsProof.Test262.EqualityHook.Query
#print axioms JsProof.Test262.EqualityHook.Query.compare
#print axioms JsProof.Test262.EqualityHook.Answer
#print axioms JsProof.Test262.EqualityHook.finish
#print axioms JsProof.Test262.EqualityHook.Final
#print axioms JsProof.Test262.EqualityHook.finish_iff
#print axioms JsProof.Test262.EqualityHook.compare
#print axioms JsProof.Test262.EqualityHook.Compared
#print axioms JsProof.Test262.EqualityHook.compare_iff
#print axioms JsProof.Test262.EqualityHook.Compared.after
#print axioms JsProof.Test262.EqualityHook.Compared.unique
#print axioms JsProof.Test262.EqualityHook.Compared.post
#print axioms JsProof.Test262.EqualityHook.Compared.abrupt
#print axioms JsProof.Test262.EqualityHook.no_fallback
#print axioms JsProof.Test262.EqualityHook.hint_pair
#print axioms JsProof.Test262.EqualityHook.Return
#print axioms JsProof.Test262.EqualityHook.remember
#print axioms JsProof.Test262.EqualityHook.box
#print axioms JsProof.Test262.EqualityHook.box_fresh
#print axioms JsProof.Test262.EqualityHook.rhs
#print axioms JsProof.Test262.EqualityHook.assigned
#print axioms JsProof.Test262.EqualityHook.fresh_return
#print axioms JsProof.Test262.EqualityHook.Expect
#print axioms JsProof.Test262.EqualityHook.accepts
#print axioms JsProof.Test262.EqualityHook.throwable
#print axioms JsProof.Test262.EqualityHook.Check
#print axioms JsProof.Test262.EqualityHook.inspect
#print axioms JsProof.Test262.EqualityHook.Inspected
#print axioms JsProof.Test262.EqualityHook.inspect_iff
#print axioms JsProof.Test262.EqualityHook.verify
#print axioms JsProof.Test262.EqualityHook.Verified
#print axioms JsProof.Test262.EqualityHook.verify_iff
#print axioms JsProof.Test262.EqualityHook.Command
#print axioms JsProof.Test262.EqualityHook.Program
#print axioms JsProof.Test262.EqualityHook.step
#print axioms JsProof.Test262.EqualityHook.Step
#print axioms JsProof.Test262.EqualityHook.step_iff
#print axioms JsProof.Test262.EqualityHook.drive
#print axioms JsProof.Test262.EqualityHook.Steps
#print axioms JsProof.Test262.EqualityHook.drive_iff
#print axioms JsProof.Test262.EqualityHook.endsWithAssertion
#print axioms JsProof.Test262.EqualityHook.hasQuery
#print axioms JsProof.Test262.EqualityHook.run
#print axioms JsProof.Test262.EqualityHook.Runs
#print axioms JsProof.Test262.EqualityHook.run_iff
#print axioms JsProof.Test262.EqualityHook.deterministic
#print axioms JsProof.Test262.EqualityHook.encounter
#print axioms JsProof.Test262.EqualityHook.Runs.conversion
#print axioms JsProof.Test262.EqualityHook.capture_complete
#print axioms JsProof.Test262.EqualityHook.no_second_attempt
#print axioms JsProof.Test262.EqualityHook.Tokens
#print axioms JsProof.Test262.EqualityHook.lex
#print axioms JsProof.Test262.EqualityHook.Read.throwsBody
#print axioms JsProof.Test262.EqualityHook.Read.assignedMethod
#print axioms JsProof.Test262.EqualityHook.Read.hint
#print axioms JsProof.Test262.EqualityHook.Read.declared
#print axioms JsProof.Test262.EqualityHook.Read.setup
#print axioms JsProof.Test262.EqualityHook.Read.atom
#print axioms JsProof.Test262.EqualityHook.Read.rhs
#print axioms JsProof.Test262.EqualityHook.Read.query
#print axioms JsProof.Test262.EqualityHook.Read.endSame
#print axioms JsProof.Test262.EqualityHook.Read.same
#print axioms JsProof.Test262.EqualityHook.Read.abrupt
#print axioms JsProof.Test262.EqualityHook.Read.command
#print axioms JsProof.Test262.EqualityHook.Read.commands
#print axioms JsProof.Test262.EqualityHook.parse
#print axioms JsProof.Test262.EqualityHook.succeeds
#print axioms JsProof.Test262.EqualityHook.check
#print axioms JsProof.Test262.EqualityHook.Effects
#print axioms JsProof.Test262.EqualityHook.succeeds_iff
#print axioms JsProof.Test262.EqualityHook.check_iff
#print axioms JsProof.Test262.EqualityHook.Pass
#print axioms JsProof.Test262.EqualityHook.pass_both
#print axioms JsProof.Test262.EqualityHook.replay
#print axioms JsProof.Test262.EqualityHook.Tests.member
#print axioms JsProof.Test262.EqualityHook.Tests.reverse
#print axioms JsProof.Test262.EqualityHook.Tests.symbolic
#print axioms JsProof.Test262.EqualityHook.Tests.num_text
#print axioms JsProof.Test262.EqualityHook.Tests.fresh
#print axioms JsProof.Test262.EqualityHook.Tests.capture
#print axioms JsProof.Test262.EqualityHook.Tests.throwing
#print axioms JsProof.Test262.EqualityHook.Tests.get
#print axioms JsProof.Test262.EqualityHook.Tests.twice
#print axioms JsProof.Test262.EqualityHook.Tests.wrong_hint
#print axioms JsProof.Test262.EqualityHook.Tests.hidden_failure
#print axioms JsProof.Test262.EqualityHook.Tests.wrong_error
#print axioms JsProof.Test262.EqualityHook.Tests.value_not_object
#print axioms JsProof.Test262.EqualityHook.Tests.no_calls
#print axioms JsProof.Test262.EqualityHook.Tests.wrong_count
#print axioms JsProof.Test262.EqualityHook.Tests.wrong_index
#print axioms JsProof.Test262.EqualityHook.Tests.strict
#print axioms JsProof.Test262.EqualityHook.Tests.restricted
#print axioms JsProof.Test262.EqualityHook.Tests.wrong_key
#print axioms JsProof.Test262.EqualityHook.Tests.extra_arg
#print axioms JsProof.Test262.EqualityHook.Tests.tail
