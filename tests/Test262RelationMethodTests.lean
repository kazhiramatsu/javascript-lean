import Test262RelationMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RelationMethod.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def skipped := "Object.defineProperty(Function.prototype,'prototype',{get:function(){throw new Test262Error('called');}});"
def captured := "var F={};var callCount=0;var thisValue,args;F[Symbol.hasInstance]=function(){thisValue=this;args=arguments;callCount+=1;};1 instanceof F;assert.sameValue(callCount,1);assert.sameValue(thisValue,F);assert.sameValue(args.length,1);"
def changed := "var getterCalled=false;function DummyError(){}Object.defineProperty(Function.prototype,'prototype',{get:function(){assert.sameValue(getterCalled,false,'once');getterCalled=true;throw new DummyError();}});"

theorem getterAbrupt :
    test (changed ++ "assert.throws(DummyError,function(){[] instanceof Function.prototype;});") = true := by kernel_rfl
theorem mismatch :
    test (changed ++ "assert.throws(TypeError,function(){[] instanceof Function.prototype;});") = false := by kernel_rfl
theorem skip :
    test (skipped ++ "var result='s' instanceof Function.prototype;assert.sameValue(result,false);") = true := by kernel_rfl
theorem objectReads :
    test (skipped ++ "var result=[] instanceof Function.prototype;assert.sameValue(result,false);") = false := by kernel_rfl
theorem getsHandler :
    test "var F={};Object.defineProperty(F,Symbol.hasInstance,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){1 instanceof F;});" = true := by kernel_rfl
theorem receivesOne : test (captured ++ "assert.sameValue(args[0],1);") = true := by kernel_rfl
theorem wrongArgument : test (captured ++ "assert.sameValue(args[0],0);") = false := by kernel_rfl
theorem wrongIndex : test (captured ++ "assert.sameValue(args[1],1);") = false := by kernel_rfl
theorem nonCallable :
    test "var F={};F[Symbol.hasInstance]=true;assert.throws(TypeError,function(){[] instanceof F;});" = true := by kernel_rfl
theorem symbolsAndNaN :
    test "var F={};F[Symbol.hasInstance]=function(){return NaN;};assert.sameValue(1 instanceof F,false);F[Symbol.hasInstance]=function(){return Symbol();};assert.sameValue(1 instanceof F,true);" = true := by kernel_rfl
theorem wrongBoolean :
    test "var F={};F[Symbol.hasInstance]=function(){return {};};assert.sameValue(1 instanceof F,false);" = false := by kernel_rfl
theorem restricted :
    test "var F={};F[Symbol.hasInstance]=function(){return\n{};};assert.sameValue(1 instanceof F,true);" = false := by kernel_rfl
theorem notAPrototype :
    test "Function.prototype.prototype='x';assert.throws(TypeError,function(){1 instanceof Function.prototype;});" = false := by kernel_rfl

end JsProof.Test262.RelationMethod.Tests

#print axioms JsProof.Test262.RelationMethod.Tokens
#print axioms JsProof.Test262.RelationMethod.lex
#print axioms JsProof.Test262.RelationMethod.Target
#print axioms JsProof.Test262.RelationMethod.Input
#print axioms JsProof.Test262.RelationMethod.Fault
#print axioms JsProof.Test262.RelationMethod.Getter
#print axioms JsProof.Test262.RelationMethod.Reply
#print axioms JsProof.Test262.RelationMethod.Code
#print axioms JsProof.Test262.RelationMethod.Definition
#print axioms JsProof.Test262.RelationMethod.Expected
#print axioms JsProof.Test262.RelationMethod.Step
#print axioms JsProof.Test262.RelationMethod.Program
#print axioms JsProof.Test262.RelationMethod.targetId
#print axioms JsProof.Test262.RelationMethod.targetKey
#print axioms JsProof.Test262.RelationMethod.ctor
#print axioms JsProof.Test262.RelationMethod.Read.primitive
#print axioms JsProof.Test262.RelationMethod.Read.input
#print axioms JsProof.Test262.RelationMethod.Read.owner
#print axioms JsProof.Test262.RelationMethod.Read.expr
#print axioms JsProof.Test262.RelationMethod.Read.throwNew
#print axioms JsProof.Test262.RelationMethod.Read.getterBody
#print axioms JsProof.Test262.RelationMethod.Read.accessor
#print axioms JsProof.Test262.RelationMethod.Read.prototype
#print axioms JsProof.Test262.RelationMethod.Read.samePrefix
#print axioms JsProof.Test262.RelationMethod.Read.expected
#print axioms JsProof.Test262.RelationMethod.Read.assertTrue
#print axioms JsProof.Test262.RelationMethod.Read.result
#print axioms JsProof.Test262.RelationMethod.Read.throws
#print axioms JsProof.Test262.RelationMethod.Read.onPrototype
#print axioms JsProof.Test262.RelationMethod.Read.assignment
#print axioms JsProof.Test262.RelationMethod.Read.closure
#print axioms JsProof.Test262.RelationMethod.Read.reply
#print axioms JsProof.Test262.RelationMethod.Read.handler
#print axioms JsProof.Test262.RelationMethod.Read.handlers
#print axioms JsProof.Test262.RelationMethod.Read.checkedNat
#print axioms JsProof.Test262.RelationMethod.Read.record
#print axioms JsProof.Test262.RelationMethod.Read.onObject
#print axioms JsProof.Test262.RelationMethod.parse
#print axioms JsProof.Test262.RelationMethod.Event
#print axioms JsProof.Test262.RelationMethod.Memory
#print axioms JsProof.Test262.RelationMethod.Store
#print axioms JsProof.Test262.RelationMethod.errorObjects
#print axioms JsProof.Test262.RelationMethod.initial
#print axioms JsProof.Test262.RelationMethod.expression
#print axioms JsProof.Test262.RelationMethod.truth
#print axioms JsProof.Test262.RelationMethod.response
#print axioms JsProof.Test262.RelationMethod.raise
#print axioms JsProof.Test262.RelationMethod.enter
#print axioms JsProof.Test262.RelationMethod.fail
#print axioms JsProof.Test262.RelationMethod.argumentsObject
#print axioms JsProof.Test262.RelationMethod.capture
#print axioms JsProof.Test262.RelationMethod.mark
#print axioms JsProof.Test262.RelationMethod.access
#print axioms JsProof.Test262.RelationMethod.callback
#print axioms JsProof.Test262.RelationMethod.callable
#print axioms JsProof.Test262.RelationMethod.lookup
#print axioms JsProof.Test262.RelationMethod.ordinary
#print axioms JsProof.Test262.RelationMethod.invoke
#print axioms JsProof.Test262.RelationMethod.ops
#print axioms JsProof.Test262.RelationMethod.run
#print axioms JsProof.Test262.RelationMethod.read_iff
#print axioms JsProof.Test262.RelationMethod.current
#print axioms JsProof.Test262.RelationMethod.ownGetter
#print axioms JsProof.Test262.RelationMethod.handler_failure
#print axioms JsProof.Test262.RelationMethod.forwarded
#print axioms JsProof.Test262.RelationMethod.singleCall
#print axioms JsProof.Test262.RelationMethod.response_truth
#print axioms JsProof.Test262.RelationMethod.null_missing
#print axioms JsProof.Test262.RelationMethod.intrinsic
#print axioms JsProof.Test262.RelationMethod.primitive_skips
#print axioms JsProof.Test262.RelationMethod.prototype_failure
#print axioms JsProof.Test262.RelationMethod.checked_failure
#print axioms JsProof.Test262.RelationMethod.prototype_walk
#print axioms JsProof.Test262.RelationMethod.register
#print axioms JsProof.Test262.RelationMethod.fields
#print axioms JsProof.Test262.RelationMethod.accessor
#print axioms JsProof.Test262.RelationMethod.assignment
#print axioms JsProof.Test262.RelationMethod.prepare
#print axioms JsProof.Test262.RelationMethod.Accessor
#print axioms JsProof.Test262.RelationMethod.Assigned
#print axioms JsProof.Test262.RelationMethod.Installed
#print axioms JsProof.Test262.RelationMethod.accessor_iff
#print axioms JsProof.Test262.RelationMethod.assignment_iff
#print axioms JsProof.Test262.RelationMethod.prepare_iff
#print axioms JsProof.Test262.RelationMethod.fresh_code
#print axioms JsProof.Test262.RelationMethod.predicted
#print axioms JsProof.Test262.RelationMethod.data
#print axioms JsProof.Test262.RelationMethod.thrown
#print axioms JsProof.Test262.RelationMethod.captured
#print axioms JsProof.Test262.RelationMethod.checks
#print axioms JsProof.Test262.RelationMethod.execute
#print axioms JsProof.Test262.RelationMethod.Processed
#print axioms JsProof.Test262.RelationMethod.execute_iff
#print axioms JsProof.Test262.RelationMethod.check
#print axioms JsProof.Test262.RelationMethod.Effects
#print axioms JsProof.Test262.RelationMethod.check_iff
#print axioms JsProof.Test262.RelationMethod.Effects.each
#print axioms JsProof.Test262.RelationMethod.Effects.checkedGetter
#print axioms JsProof.Test262.RelationMethod.Effects.skipped
#print axioms JsProof.Test262.RelationMethod.Pass
#print axioms JsProof.Test262.RelationMethod.pass_both
#print axioms JsProof.Test262.RelationMethod.replay
#print axioms JsProof.Test262.RelationMethod.Tests.getterAbrupt
#print axioms JsProof.Test262.RelationMethod.Tests.mismatch
#print axioms JsProof.Test262.RelationMethod.Tests.skip
#print axioms JsProof.Test262.RelationMethod.Tests.objectReads
#print axioms JsProof.Test262.RelationMethod.Tests.getsHandler
#print axioms JsProof.Test262.RelationMethod.Tests.receivesOne
#print axioms JsProof.Test262.RelationMethod.Tests.wrongArgument
#print axioms JsProof.Test262.RelationMethod.Tests.wrongIndex
#print axioms JsProof.Test262.RelationMethod.Tests.nonCallable
#print axioms JsProof.Test262.RelationMethod.Tests.symbolsAndNaN
#print axioms JsProof.Test262.RelationMethod.Tests.wrongBoolean
#print axioms JsProof.Test262.RelationMethod.Tests.restricted
#print axioms JsProof.Test262.RelationMethod.Tests.notAPrototype
