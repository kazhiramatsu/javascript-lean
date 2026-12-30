import Test262CallTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallTarget.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var newTarget=null;function f(){newTarget=new.target;}f();assert.sameValue(newTarget,undefined,\"capture\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f.apply({});assert.sameValue(newTarget,undefined,\"capture\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f.call({});assert.sameValue(newTarget,undefined,\"capture\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}Reflect.apply(f,{},[]);assert.sameValue(newTarget,undefined,\"capture\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f``;assert.sameValue(newTarget,undefined,\"capture\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;var obj={get m(){newTarget=new.target;}};obj.m;assert.sameValue(newTarget,undefined,\"capture\");" = some true := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}new f;assert.sameValue(newTarget,f,\"capture\");newTarget=null;new f();assert.sameValue(newTarget,f,\"capture\");" = some true := by kernel_rfl
example : inspect "var customNewTarget=function(){};var newTarget=null;function f(){newTarget=new.target;}Reflect.construct(f,[]);assert.sameValue(newTarget,f,\"capture\");Reflect.construct(f,[],customNewTarget);assert.sameValue(newTarget,customNewTarget,\"capture\");" = some true := by kernel_rfl
example : inspect "var customNewTarget=function(){};var newTarget=null;function f(){newTarget=new.target;}Reflect.construct(f,[]);assert.sameValue(newTarget,f,\"capture\");Reflect.construct(f,[],customNewTarget);assert.sameValue(newTarget,f,\"capture\");" = some false := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}new f;assert.sameValue(newTarget,undefined,\"capture\");newTarget=null;new f();assert.sameValue(newTarget,f,\"capture\");" = some false := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f();assert.sameValue(newTarget,f,\"capture\");" = some false := by kernel_rfl
example : inspect "var newTarget=null;var obj={get m(){newTarget=new.target;}};obj.m();assert.sameValue(newTarget,undefined,\"capture\");" = none := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f`a`;assert.sameValue(newTarget,undefined,\"capture\");" = none := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f`${1}`;assert.sameValue(newTarget,undefined,\"capture\");" = none := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f.apply({},[]);assert.sameValue(newTarget,undefined,\"capture\");" = none := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=this;}f.call({});assert.sameValue(newTarget,undefined,\"capture\");" = none := by kernel_rfl
example : inspect "var customNewTarget=function(){};var newTarget=null;function f(){newTarget=new.target;}Reflect.construct(f,[]);assert.sameValue(newTarget,f,\"capture\");Reflect.construct(f,[],f);assert.sameValue(newTarget,customNewTarget,\"capture\");" = none := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}new f;assert.sameValue(newTarget,f,\"capture\");new f();assert.sameValue(newTarget,f,\"capture\");" = none := by kernel_rfl
example : inspect "var newTarget=null;function f(){newTarget=new.target;}f();assert.sameValue(newTarget,undefined,\"capture\");newTarget=null;" = none := by kernel_rfl

end JsProof.Test262.CallTarget.Tests

#print axioms JsProof.Test262.CallTarget.Store
#print axioms JsProof.Test262.CallTarget.slot
#print axioms JsProof.Test262.CallTarget.global
#print axioms JsProof.Test262.CallTarget.null
#print axioms JsProof.Test262.CallTarget.Frame
#print axioms JsProof.Test262.CallTarget.Frame.value
#print axioms JsProof.Test262.CallTarget.getNewTarget
#print axioms JsProof.Test262.CallTarget.call
#print axioms JsProof.Test262.CallTarget.enter
#print axioms JsProof.Test262.CallTarget.called
#print axioms JsProof.Test262.CallTarget.entered
#print axioms JsProof.Test262.CallTarget.lexical
#print axioms JsProof.Test262.CallTarget.derived_this
#print axioms JsProof.Test262.CallTarget.save
#print axioms JsProof.Test262.CallTarget.Recorded
#print axioms JsProof.Test262.CallTarget.recorded
#print axioms JsProof.Test262.CallTarget.body
#print axioms JsProof.Test262.CallTarget.New
#print axioms JsProof.Test262.CallTarget.constructed
#print axioms JsProof.Test262.CallTarget.root
#print axioms JsProof.Test262.CallTarget.arr
#print axioms JsProof.Test262.CallTarget.empty
#print axioms JsProof.Test262.CallTarget.initial
#print axioms JsProof.Test262.CallTarget.f
#print axioms JsProof.Test262.CallTarget.custom
#print axioms JsProof.Test262.CallTarget.obj
#print axioms JsProof.Test262.CallTarget.put
#print axioms JsProof.Test262.CallTarget.declared
#print axioms JsProof.Test262.CallTarget.first
#print axioms JsProof.Test262.CallTarget.bound
#print axioms JsProof.Test262.CallTarget.normal
#print axioms JsProof.Test262.CallTarget.ready
#print axioms JsProof.Test262.CallTarget.read
#print axioms JsProof.Test262.CallTarget.Declared
#print axioms JsProof.Test262.CallTarget.basic
#print axioms JsProof.Test262.CallTarget.before
#print axioms JsProof.Test262.CallTarget.pending
#print axioms JsProof.Test262.CallTarget.reserved
#print axioms JsProof.Test262.CallTarget.made
#print axioms JsProof.Test262.CallTarget.extra
#print axioms JsProof.Test262.CallTarget.supplied
#print axioms JsProof.Test262.CallTarget.Custom
#print axioms JsProof.Test262.CallTarget.customized
#print axioms JsProof.Test262.CallTarget.m
#print axioms JsProof.Test262.CallTarget.handle
#print axioms JsProof.Test262.CallTarget.getter
#print axioms JsProof.Test262.CallTarget.newSlot
#print axioms JsProof.Test262.CallTarget.withSlot
#print axioms JsProof.Test262.CallTarget.objectSlot
#print axioms JsProof.Test262.CallTarget.withObject
#print axioms JsProof.Test262.CallTarget.created
#print axioms JsProof.Test262.CallTarget.populated
#print axioms JsProof.Test262.CallTarget.memberState
#print axioms JsProof.Test262.CallTarget.Literal
#print axioms JsProof.Test262.CallTarget.literal
#print axioms JsProof.Test262.CallTarget.ops
#print axioms JsProof.Test262.CallTarget.readArgs
#print axioms JsProof.Test262.CallTarget.enabled
#print axioms JsProof.Test262.CallTarget.invoke
#print axioms JsProof.Test262.CallTarget.bare
#print axioms JsProof.Test262.CallTarget.direct
#print axioms JsProof.Test262.CallTarget.explicit
#print axioms JsProof.Test262.CallTarget.Forward
#print axioms JsProof.Test262.CallTarget.Forward.reflects
#print axioms JsProof.Test262.CallTarget.Forward.request
#print axioms JsProof.Test262.CallTarget.Forwarded
#print axioms JsProof.Test262.CallTarget.forwarded
#print axioms JsProof.Test262.CallTarget.getters
#print axioms JsProof.Test262.CallTarget.Property
#print axioms JsProof.Test262.CallTarget.property
#print axioms JsProof.Test262.CallTarget.pieces
#print axioms JsProof.Test262.CallTarget.tag
#print axioms JsProof.Test262.CallTarget.Tagged
#print axioms JsProof.Test262.CallTarget.tagged
#print axioms JsProof.Test262.CallTarget.plainOne
#print axioms JsProof.Test262.CallTarget.plainTwo
#print axioms JsProof.Test262.CallTarget.Twice
#print axioms JsProof.Test262.CallTarget.twice
#print axioms JsProof.Test262.CallTarget.constructors
#print axioms JsProof.Test262.CallTarget.construct
#print axioms JsProof.Test262.CallTarget.Reflected
#print axioms JsProof.Test262.CallTarget.reflected
#print axioms JsProof.Test262.CallTarget.arguments
#print axioms JsProof.Test262.CallTarget.ordinaryResult
#print axioms JsProof.Test262.CallTarget.nextArgs
#print axioms JsProof.Test262.CallTarget.customResult
#print axioms JsProof.Test262.CallTarget.Reflects
#print axioms JsProof.Test262.CallTarget.reflects
#print axioms JsProof.Test262.CallTarget.lex
#print axioms JsProof.Test262.CallTarget.Expected
#print axioms JsProof.Test262.CallTarget.Expected.value
#print axioms JsProof.Test262.CallTarget.Ordinary
#print axioms JsProof.Test262.CallTarget.Program
#print axioms JsProof.Test262.CallTarget.approved
#print axioms JsProof.Test262.CallTarget.Ordinary.Ran
#print axioms JsProof.Test262.CallTarget.Observed
#print axioms JsProof.Test262.CallTarget.evaluated
#print axioms JsProof.Test262.CallTarget.saved
#print axioms JsProof.Test262.CallTarget.reset
#print axioms JsProof.Test262.CallTarget.declaredTarget
#print axioms JsProof.Test262.CallTarget.declaredFunction
#print axioms JsProof.Test262.CallTarget.checkBegin
#print axioms JsProof.Test262.CallTarget.checkEnd
#print axioms JsProof.Test262.CallTarget.expected
#print axioms JsProof.Test262.CallTarget.ordinaryInput
#print axioms JsProof.Test262.CallTarget.declaredClient
#print axioms JsProof.Test262.CallTarget.constructBegin
#print axioms JsProof.Test262.CallTarget.reflectClient
#print axioms JsProof.Test262.CallTarget.getClient
#print axioms JsProof.Test262.CallTarget.parse
#print axioms JsProof.Test262.CallTarget.Pass
#print axioms JsProof.Test262.CallTarget.verified
#print axioms JsProof.Test262.CallTarget.Pass.replay
