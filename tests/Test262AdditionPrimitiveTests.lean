import Test262AdditionPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AdditionPrimitive.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (AdditionPrimitive.allocate (initial .outcome) blank).extra.payload = .object 10 := by kernel_rfl
example : testError (initial .method) 4 = false := by kernel_rfl
example : testError firstGetter.2 10 = true := by kernel_rfl
example : defaultHint = GeneratorMeta.str "default" := by kernel_rfl

example : inspect "var thrower={};var counter={};var callCount=0;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){throw new Test262Error();}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){callCount+=1;}});assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(callCount,0);assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect "var thrower={};var counter={};var log;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){log+=\"accessThrower\";return function(){throw new Test262Error();};}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){log+=\"accessCounter\";return function(){log+=\"callCounter\";};}});log=\"\";assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(log,\"accessThrower\");log=\"\";assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(log,\"accessCountercallCounteraccessThrower\");" = some true := by kernel_rfl
example : inspect "var left={};var right={};var log=\"\";var leftThisVal,rightThisVal,leftArgs,rightArgs;left[Symbol.toPrimitive]=function(){log+=\"left\";leftThisVal=this;leftArgs=arguments;};right[Symbol.toPrimitive]=function(){log+=\"right\";rightThisVal=this;rightArgs=arguments;};left+right;assert.sameValue(log,\"leftright\", \"custom\");assert.sameValue(leftThisVal,left, \"custom\");assert.sameValue(leftArgs.length,1, \"custom\");assert.sameValue(leftArgs[0],\"default\", \"custom\");assert.sameValue(rightThisVal,right, \"custom\");assert.sameValue(rightArgs.length,1, \"custom\");assert.sameValue(rightArgs[0],\"default\", \"custom\");" = some true := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal={};assert.throws(TypeError,function(){1+y;},\"x\");assert.throws(TypeError,function(){y+\"x\";},\"x\");retVal=(function(){return arguments;}());assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+2;},\"x\");" = some true := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal=52;assert.sameValue(1+y,53);assert.sameValue(y+3,55);assert.sameValue(\"a\"+y,\"a52\");assert.sameValue(y+\"b\",\"52b\");retVal=\"a\";assert.sameValue(1+y,\"1a\");assert.sameValue(y+2,\"a2\");assert.sameValue(\"b\"+y,\"ba\");assert.sameValue(y+\"a\",\"aa\");retVal=Symbol.toPrimitive;assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+3;},\"x\");assert.throws(TypeError,function(){\"\"+y;},\"x\");assert.throws(TypeError,function(){y+\"a\";},\"x\");" = some true := by kernel_rfl
example : inspect "var thrower={};var counter={};var callCount=0;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){throw new Test262Error();}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){callCount+=1;}});assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(callCount,9);assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect "var thrower={};var counter={};var log;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){log+=\"accessThrower\";return function(){throw new Test262Error();};}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){log+=\"accessCounter\";return function(){log+=\"callCounter\";};}});log=\"\";assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(log,\"accessThrower\");log=\"\";assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(log,\"accessCounteraccessThrower\");" = some false := by kernel_rfl
example : inspect "var left={};var right={};var log=\"\";var leftThisVal,rightThisVal,leftArgs,rightArgs;left[Symbol.toPrimitive]=function(){log+=\"left\";leftThisVal=this;leftArgs=arguments;};right[Symbol.toPrimitive]=function(){log+=\"right\";rightThisVal=this;rightArgs=arguments;};left+right;assert.sameValue(log,\"leftright\", \"custom\");assert.sameValue(leftThisVal,left, \"custom\");assert.sameValue(leftArgs.length,2, \"custom\");assert.sameValue(leftArgs[0],\"default\", \"custom\");assert.sameValue(rightThisVal,right, \"custom\");assert.sameValue(rightArgs.length,1, \"custom\");assert.sameValue(rightArgs[0],\"default\", \"custom\");" = some false := by kernel_rfl
example : inspect "var left={};var right={};var log=\"\";var leftThisVal,rightThisVal,leftArgs,rightArgs;left[Symbol.toPrimitive]=function(){log+=\"left\";leftThisVal=this;leftArgs=arguments;};right[Symbol.toPrimitive]=function(){log+=\"right\";rightThisVal=this;rightArgs=arguments;};left+right;assert.sameValue(log,\"leftright\", \"custom\");assert.sameValue(leftThisVal,left, \"custom\");assert.sameValue(leftArgs.length,1, \"custom\");assert.sameValue(leftArgs[0],\"number\", \"custom\");assert.sameValue(rightThisVal,right, \"custom\");assert.sameValue(rightArgs.length,1, \"custom\");assert.sameValue(rightArgs[0],\"default\", \"custom\");" = some false := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal=52;assert.sameValue(1+y,52);assert.sameValue(y+3,55);assert.sameValue(\"a\"+y,\"a52\");assert.sameValue(y+\"b\",\"52b\");retVal=\"a\";assert.sameValue(1+y,\"1a\");assert.sameValue(y+2,\"a2\");assert.sameValue(\"b\"+y,\"ba\");assert.sameValue(y+\"a\",\"aa\");retVal=Symbol.toPrimitive;assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+3;},\"x\");assert.throws(TypeError,function(){\"\"+y;},\"x\");assert.throws(TypeError,function(){y+\"a\";},\"x\");" = some false := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal={};assert.sameValue(y+1,1);" = some false := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal=\"three\";assert.throws(TypeError,function(){y+1;},\"x\");" = some false := by kernel_rfl
example : inspect "var thrower={};var counter={};var callCount=0;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){throw/*\n*/new Test262Error();}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){callCount+=1;}});assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(callCount,0);assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect "var thrower={};var counter={};var log;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){log+=\"accessThrower\";return\nfunction(){throw new Test262Error();};}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){log+=\"accessCounter\";return function(){log+=\"callCounter\";};}});log=\"\";assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(log,\"accessThrower\");log=\"\";assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(log,\"accessCountercallCounteraccessThrower\");" = none := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal={};assert.throws(TypeError,function(){1+y;},\"x\");assert.throws(TypeError,function(){y+\"x\";},\"x\");retVal=(function(){return\narguments;}());assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+2;},\"x\");" = none := by kernel_rfl
example : inspect "var left={};var right={};var log=\"\";var leftThisVal,rightThisVal,leftArgs,rightArgs;left[Symbol.toPrimitive]=function(){log+=\"left\";leftThisVal=right;leftArgs=arguments;};right[Symbol.toPrimitive]=function(){log+=\"right\";rightThisVal=this;rightArgs=arguments;};left+right;assert.sameValue(log,\"leftright\", \"custom\");assert.sameValue(leftThisVal,left, \"custom\");assert.sameValue(leftArgs.length,1, \"custom\");assert.sameValue(leftArgs[0],\"default\", \"custom\");assert.sameValue(rightThisVal,right, \"custom\");assert.sameValue(rightArgs.length,1, \"custom\");assert.sameValue(rightArgs[0],\"default\", \"custom\");" = none := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal={};assert.throws(Test262Error,function(){1+y;},\"x\");assert.throws(TypeError,function(){y+\"x\";},\"x\");retVal=(function(){return arguments;}());assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+2;},\"x\");" = none := by kernel_rfl
example : inspect "var thrower={};var counter={};var callCount=0;Object.defineProperty(thrower,Symbol.toPrimitive,{get:function(){throw new Test262Error();}});Object.defineProperty(counter,Symbol.toPrimitive,{get:function(){callCount+=1;}});assert.throws(Test262Error,function(){thrower+counter;},\"x\");assert.sameValue(callCount,0);assert.throws(Test262Error,function(){counter+thrower;},\"x\");assert.sameValue(callCount,1);f();" = none := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal=52;assert.sameValue(1+y,53);assert.sameValue(y+3,55);assert.sameValue(\"a\"+y,\"a52\");assert.sameValue(y+\"b\",\"52b\");retVal=\"a\";assert.sameValue(1+y,\"1a\");assert.sameValue(y+2,\"a2\");assert.sameValue(\"b\"+y,\"ba\");assert.sameValue(y+\"a\",\"aa\");retVal=Symbol.toPrimitive;assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+3;},\"x\");assert.throws(TypeError,function(){\"\"+y;},\"x\");assert.throws(TypeError,function(){y+\"a\";},\"x\");retVal=3;" = none := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal=2;" = none := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};assert.sameValue(y+1,1);" = none := by kernel_rfl
example : inspect "var y={};var retVal;y[Symbol.toPrimitive]=function(){return retVal;};retVal=9007199254740993;assert.sameValue(1+y,53);assert.sameValue(y+3,55);assert.sameValue(\"a\"+y,\"a52\");assert.sameValue(y+\"b\",\"52b\");retVal=\"a\";assert.sameValue(1+y,\"1a\");assert.sameValue(y+2,\"a2\");assert.sameValue(\"b\"+y,\"ba\");assert.sameValue(y+\"a\",\"aa\");retVal=Symbol.toPrimitive;assert.throws(TypeError,function(){2+y;},\"x\");assert.throws(TypeError,function(){y+3;},\"x\");assert.throws(TypeError,function(){\"\"+y;},\"x\");assert.throws(TypeError,function(){y+\"a\";},\"x\");" = none := by kernel_rfl

end JsProof.Test262.AdditionPrimitive.Tests

#print axioms JsProof.Test262.AdditionPrimitive.Family
#print axioms JsProof.Test262.AdditionPrimitive.Event
#print axioms JsProof.Test262.AdditionPrimitive.Capture
#print axioms JsProof.Test262.AdditionPrimitive.State
#print axioms JsProof.Test262.AdditionPrimitive.Store
#print axioms JsProof.Test262.AdditionPrimitive.Answer
#print axioms JsProof.Test262.AdditionPrimitive.Result
#print axioms JsProof.Test262.AdditionPrimitive.primitive
#print axioms JsProof.Test262.AdditionPrimitive.hookKey
#print axioms JsProof.Test262.AdditionPrimitive.defaultHint
#print axioms JsProof.Test262.AdditionPrimitive.blank
#print axioms JsProof.Test262.AdditionPrimitive.accessor
#print axioms JsProof.Test262.AdditionPrimitive.assigned
#print axioms JsProof.Test262.AdditionPrimitive.slot
#print axioms JsProof.Test262.AdditionPrimitive.root
#print axioms JsProof.Test262.AdditionPrimitive.initial
#print axioms JsProof.Test262.AdditionPrimitive.bare
#print axioms JsProof.Test262.AdditionPrimitive.inactive
#print axioms JsProof.Test262.AdditionPrimitive.descriptor
#print axioms JsProof.Test262.AdditionPrimitive.assignment
#print axioms JsProof.Test262.AdditionPrimitive.note
#print axioms JsProof.Test262.AdditionPrimitive.append
#print axioms JsProof.Test262.AdditionPrimitive.exception
#print axioms JsProof.Test262.AdditionPrimitive.fail
#print axioms JsProof.Test262.AdditionPrimitive.allocated
#print axioms JsProof.Test262.AdditionPrimitive.fresh_error
#print axioms JsProof.Test262.AdditionPrimitive.closure
#print axioms JsProof.Test262.AdditionPrimitive.captured
#print axioms JsProof.Test262.AdditionPrimitive.fresh_method
#print axioms JsProof.Test262.AdditionPrimitive.readHook
#print axioms JsProof.Test262.AdditionPrimitive.getter
#print axioms JsProof.Test262.AdditionPrimitive.tags
#print axioms JsProof.Test262.AdditionPrimitive.inspect
#print axioms JsProof.Test262.AdditionPrimitive.hook
#print axioms JsProof.Test262.AdditionPrimitive.owner
#print axioms JsProof.Test262.AdditionPrimitive.dispatch
#print axioms JsProof.Test262.AdditionPrimitive.ops
#print axioms JsProof.Test262.AdditionPrimitive.arithmetic
#print axioms JsProof.Test262.AdditionPrimitive.add
#print axioms JsProof.Test262.AdditionPrimitive.Added
#print axioms JsProof.Test262.AdditionPrimitive.addition
#print axioms JsProof.Test262.AdditionPrimitive.Added.unique
#print axioms JsProof.Test262.AdditionPrimitive.hint
#print axioms JsProof.Test262.AdditionPrimitive.default_argument
#print axioms JsProof.Test262.AdditionPrimitive.getter_access
#print axioms JsProof.Test262.AdditionPrimitive.reset
#print axioms JsProof.Test262.AdditionPrimitive.testError
#print axioms JsProof.Test262.AdditionPrimitive.firstGetter
#print axioms JsProof.Test262.AdditionPrimitive.secondGetter
#print axioms JsProof.Test262.AdditionPrimitive.getter_order
#print axioms JsProof.Test262.AdditionPrimitive.ordinary_fallback
#print axioms JsProof.Test262.AdditionPrimitive.firstMethod
#print axioms JsProof.Test262.AdditionPrimitive.secondMethod
#print axioms JsProof.Test262.AdditionPrimitive.method_order
#print axioms JsProof.Test262.AdditionPrimitive.received
#print axioms JsProof.Test262.AdditionPrimitive.Argument
#print axioms JsProof.Test262.AdditionPrimitive.inspected
#print axioms JsProof.Test262.AdditionPrimitive.assign
#print axioms JsProof.Test262.AdditionPrimitive.startWith
#print axioms JsProof.Test262.AdditionPrimitive.rejects_object
#print axioms JsProof.Test262.AdditionPrimitive.primitive_left
#print axioms JsProof.Test262.AdditionPrimitive.primitive_right
#print axioms JsProof.Test262.AdditionPrimitive.counted
#print axioms JsProof.Test262.AdditionPrimitive.symbol_errors
#print axioms JsProof.Test262.AdditionPrimitive.Atom
#print axioms JsProof.Test262.AdditionPrimitive.Atom.value
#print axioms JsProof.Test262.AdditionPrimitive.Payload
#print axioms JsProof.Test262.AdditionPrimitive.allocate
#print axioms JsProof.Test262.AdditionPrimitive.Payload.write
#print axioms JsProof.Test262.AdditionPrimitive.Field
#print axioms JsProof.Test262.AdditionPrimitive.capture
#print axioms JsProof.Test262.AdditionPrimitive.argument
#print axioms JsProof.Test262.AdditionPrimitive.Field.read
#print axioms JsProof.Test262.AdditionPrimitive.Expect
#print axioms JsProof.Test262.AdditionPrimitive.Expect.accepts
#print axioms JsProof.Test262.AdditionPrimitive.Action
#print axioms JsProof.Test262.AdditionPrimitive.step
#print axioms JsProof.Test262.AdditionPrimitive.Did
#print axioms JsProof.Test262.AdditionPrimitive.step_iff
#print axioms JsProof.Test262.AdditionPrimitive.run
#print axioms JsProof.Test262.AdditionPrimitive.Runs
#print axioms JsProof.Test262.AdditionPrimitive.run_iff
#print axioms JsProof.Test262.AdditionPrimitive.Runs.unique
#print axioms JsProof.Test262.AdditionPrimitive.Program
#print axioms JsProof.Test262.AdditionPrimitive.approved
#print axioms JsProof.Test262.AdditionPrimitive.approved_iff
#print axioms JsProof.Test262.AdditionPrimitive.lex
#print axioms JsProof.Test262.AdditionPrimitive.Read.same
#print axioms JsProof.Test262.AdditionPrimitive.Read.throws
#print axioms JsProof.Test262.AdditionPrimitive.Read.fnHead
#print axioms JsProof.Test262.AdditionPrimitive.Read.symbol
#print axioms JsProof.Test262.AdditionPrimitive.Read.lvalue
#print axioms JsProof.Test262.AdditionPrimitive.Read.atom
#print axioms JsProof.Test262.AdditionPrimitive.Read.closeMessage
#print axioms JsProof.Test262.AdditionPrimitive.Read.check
#print axioms JsProof.Test262.AdditionPrimitive.Read.observes
#print axioms JsProof.Test262.AdditionPrimitive.Read.recordMethod
#print axioms JsProof.Test262.AdditionPrimitive.Read.inspect
#print axioms JsProof.Test262.AdditionPrimitive.Read.error
#print axioms JsProof.Test262.AdditionPrimitive.Read.getter
#print axioms JsProof.Test262.AdditionPrimitive.Read.trial
#print axioms JsProof.Test262.AdditionPrimitive.Read.fails
#print axioms JsProof.Test262.AdditionPrimitive.Read.payload
#print axioms JsProof.Test262.AdditionPrimitive.Read.pair
#print axioms JsProof.Test262.AdditionPrimitive.Read.result
#print axioms JsProof.Test262.AdditionPrimitive.Read.tail
#print axioms JsProof.Test262.AdditionPrimitive.Read.outcome
#print axioms JsProof.Test262.AdditionPrimitive.parse
#print axioms JsProof.Test262.AdditionPrimitive.Pass
#print axioms JsProof.Test262.AdditionPrimitive.verified
#print axioms JsProof.Test262.AdditionPrimitive.Pass.replay
