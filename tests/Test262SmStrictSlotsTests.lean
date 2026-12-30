import Test262SmStrictSlots
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictSlots.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function fn(){return function(a,b){};}assert.sameValue(testLenientAndStrict('var f=fn();f.length=2;f.length',returns(2),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var f=fn();delete f.prototype',returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function fn(){return function(a,b,c){};}assert.sameValue(testLenientAndStrict('var f=fn();f.length=2;f.length',returns(2),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var f=fn();delete f.prototype',returns(false),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function fn(){return function(a,b){};}assert.sameValue(testLenientAndStrict('var f=fn();f.length=2;f.length',returns(2),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var f=fn();delete f.prototype',returns(true),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function fn(){return function(a,b){};}assert.sameValue(testLenientAndStrict('var f=fn();f.prototype=2;f.length',returns(2),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var f=fn();delete f.prototype',returns(false),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function fn(){return\nfunction(a,b){};}assert.sameValue(testLenientAndStrict('var f=fn();f.length=2;f.length',returns(2),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var f=fn();delete f.prototype',returns(false),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function fn(){return function(a,a){};}assert.sameValue(testLenientAndStrict('var f=fn();f.length=2;f.length',returns(2),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var f=fn();delete f.prototype',returns(false),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:true},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[2]=19'),returns(19),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[4]=19'),returns(19),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(x){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function callFunctionBody(expr){return\n('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return\\n('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBodyX('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);fail();" = none := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}" = some false := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('delete arguments[1]'),returns(true),returns(true)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[2]=10'),returns(10),returns(10)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('delete arguments[3]'),returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[0]=11'),returns(11),returns(11)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('delete arguments[0]'),returns(true),returns(true)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=11'),returns(11),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('delete arguments[1]'),returns(true),returns(true)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[2]=11'),returns(11),returns(11)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('delete arguments[2]'),returns(false),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[3]=11'),returns(11),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict(callFunctionBody('delete arguments[3]'),returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n'\n + '})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n'\n + '}' + ')(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n'\n + expr + '})(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n'\n ' })(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = none := by kernel_rfl
example : inspect "function callFunctionBody(expr){return ('(function f(){\\n'+'Object.defineProperties(arguments,{1:{writable:false},2:{configurable:false},3:{writable:false,configurable:false}});\\n'+'return ('+expr+');\\n'\n + '}); foo();(0,1,2,3);');}assert.sameValue(testLenientAndStrict(callFunctionBody('arguments[1]=19'),returns(19),raisesException(TypeError)),true);" = some false := by kernel_rfl

end JsProof.Test262.SmStrictSlots.Tests

#print axioms JsProof.Test262.SmStrictSlots.lex
#print axioms JsProof.Test262.SmStrictSlots.piece
#print axioms JsProof.Test262.SmStrictSlots.scheme
#print axioms JsProof.Test262.SmStrictSlots.Factory
#print axioms JsProof.Test262.SmStrictSlots.Factory.code
#print axioms JsProof.Test262.SmStrictSlots.RequestRow
#print axioms JsProof.Test262.SmStrictSlots.RequestRow.expand
#print axioms JsProof.Test262.SmStrictSlots.Program
#print axioms JsProof.Test262.SmStrictSlots.returned
#print axioms JsProof.Test262.SmStrictSlots.literalTail
#print axioms JsProof.Test262.SmStrictSlots.argumentParts
#print axioms JsProof.Test262.SmStrictSlots.argument
#print axioms JsProof.Test262.SmStrictSlots.row
#print axioms JsProof.Test262.SmStrictSlots.rows
#print axioms JsProof.Test262.SmStrictSlots.parse
#print axioms JsProof.Test262.SmStrictSlots.Program.requests
#print axioms JsProof.Test262.SmStrictSlots.expanded
#print axioms JsProof.Test262.SmStrictSlots.applied
#print axioms JsProof.Test262.SmStrictSlots.Flags
#print axioms JsProof.Test262.SmStrictSlots.Subject
#print axioms JsProof.Test262.SmStrictSlots.Action
#print axioms JsProof.Test262.SmStrictSlots.Query
#print axioms JsProof.Test262.SmStrictSlots.attr
#print axioms JsProof.Test262.SmStrictSlots.descriptor
#print axioms JsProof.Test262.SmStrictSlots.index
#print axioms JsProof.Test262.SmStrictSlots.op
#print axioms JsProof.Test262.SmStrictSlots.functionOp
#print axioms JsProof.Test262.SmStrictSlots.shape
#print axioms JsProof.Test262.SmStrictSlots.args
#print axioms JsProof.Test262.SmStrictSlots.no_binding
#print axioms JsProof.Test262.SmStrictSlots.argumentObject
#print axioms JsProof.Test262.SmStrictSlots.argument_slot
#print axioms JsProof.Test262.SmStrictSlots.source
#print axioms JsProof.Test262.SmStrictSlots.define
#print axioms JsProof.Test262.SmStrictSlots.configured
#print axioms JsProof.Test262.SmStrictSlots.Configuration
#print axioms JsProof.Test262.SmStrictSlots.configured_iff
#print axioms JsProof.Test262.SmStrictSlots.fn
#print axioms JsProof.Test262.SmStrictSlots.Fresh
#print axioms JsProof.Test262.SmStrictSlots.fresh
#print axioms JsProof.Test262.SmStrictSlots.create
#print axioms JsProof.Test262.SmStrictSlots.Created
#print axioms JsProof.Test262.SmStrictSlots.created
#print axioms JsProof.Test262.SmStrictSlots.assign
#print axioms JsProof.Test262.SmStrictSlots.remove
#print axioms JsProof.Test262.SmStrictSlots.deleted
#print axioms JsProof.Test262.SmStrictSlots.Deleted
#print axioms JsProof.Test262.SmStrictSlots.deleted_iff
#print axioms JsProof.Test262.SmStrictSlots.action
#print axioms JsProof.Test262.SmStrictSlots.Executes
#print axioms JsProof.Test262.SmStrictSlots.action_iff
#print axioms JsProof.Test262.SmStrictSlots.updated
#print axioms JsProof.Test262.SmStrictSlots.readSkipped
#print axioms JsProof.Test262.SmStrictSlots.execute
#print axioms JsProof.Test262.SmStrictSlots.model
#print axioms JsProof.Test262.SmStrictSlots.VerifiedRequest
#print axioms JsProof.Test262.SmStrictSlots.effects
#print axioms JsProof.Test262.SmStrictSlots.approved
#print axioms JsProof.Test262.SmStrictSlots.Runs
#print axioms JsProof.Test262.SmStrictSlots.approved_iff
#print axioms JsProof.Test262.SmStrictSlots.Runs.every
#print axioms JsProof.Test262.SmStrictSlots.Pass
#print axioms JsProof.Test262.SmStrictSlots.verified
#print axioms JsProof.Test262.SmStrictSlots.Pass.replay
