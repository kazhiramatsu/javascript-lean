import Test262NumberHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumberHooks.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : returns ⟨some (.text [51]),some .raise,some 9,true⟩ (.ofNat 3) = true := by kernel_rfl
example : returns ⟨none,none,some 7,false⟩ .nan = true := by kernel_rfl
example : approved (.denial ⟨some .fresh,some .raise,none,false⟩) = false := by kernel_rfl
example : inspect "try{var __obj={toString:function(){return \"2\"},valueOf:function(){return new Object()}}\nassert.sameValue(Number(__obj),2);}catch(e){throw new Test262Error(\"A\"+(e));}" = some true := by kernel_rfl
example : inspect "try{var __obj={valueOf:function(){return new Object;},toString:function(){return new Object();}}\nNumber(__obj);throw new Test262Error(\"B\"+(Number(__obj)));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = some true := by kernel_rfl
example : inspect "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){Number(obj2);});assert.throws(Test262Error,function(){new Number(obj1);});assert.throws(Test262Error,function(){new Number(obj2);});" = some true := by kernel_rfl
example : inspect "try{var __obj={toString:function(){return \"2\"},valueOf:function(){return new Object()}}\nassert.sameValue(Number(__obj),3);}catch(e){throw new Test262Error(\"A\"+(e));}" = some false := by kernel_rfl
example : inspect "try{var __obj={toString:function(){return\n\"2\"},valueOf:function(){return new Object()}}\nassert.sameValue(Number(__obj),2);}catch(e){throw new Test262Error(\"A\"+(e));}" = none := by kernel_rfl
example : inspect "try{var __obj={toString:function(){return \"2\"},valueOf:function(){return new Object(4)}}\nassert.sameValue(Number(__obj),2);}catch(e){throw new Test262Error(\"A\"+(e));}" = none := by kernel_rfl
example : inspect "try{var __obj={valueOf:function(){return new Object;},toString:function(){return new Object();}}\nNumber(__obj);throw new Test262Error(\"B\"+(Number({})));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = none := by kernel_rfl
example : inspect "try{var __obj={valueOf:function(){return new Object;},toString:function(){return new Object();}}\nNumber(__obj);throw\nnew Test262Error(\"B\"+(Number(__obj)));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = none := by kernel_rfl
example : inspect "try{var __obj={valueOf:function(){return new Object;},toString:function(){return new Object();}} Number(__obj);throw new Test262Error(\"B\"+(Number(__obj)));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = none := by kernel_rfl
example : inspect "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){new Number(obj1);});assert.throws(Test262Error,function(){new Number(obj2);});" = some false := by kernel_rfl
example : inspect "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){Number(obj2);});assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){new Number(obj2);});" = some false := by kernel_rfl
example : inspect "var obj1={valueOf:function(){throw\nnew Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){Number(obj2);});assert.throws(Test262Error,function(){new Number(obj1);});assert.throws(Test262Error,function(){new Number(obj2);});" = none := by kernel_rfl
example : inspect "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){Number(obj1);});assert.throws(Test262Error,function(){Number(obj2);});assert.throws(Test262Error,function(){new Number(obj1);});assert.throws(Test262Error,function(){new Number(obj2);});Number(obj1);" = none := by kernel_rfl

end JsProof.Test262.NumberHooks.Tests

#print axioms JsProof.Test262.NumberHooks.V
#print axioms JsProof.Test262.NumberHooks.Body
#print axioms JsProof.Test262.NumberHooks.Methods
#print axioms JsProof.Test262.NumberHooks.Site
#print axioms JsProof.Test262.NumberHooks.Site.id
#print axioms JsProof.Test262.NumberHooks.Site.value
#print axioms JsProof.Test262.NumberHooks.Site.text
#print axioms JsProof.Test262.NumberHooks.Site.other
#print axioms JsProof.Test262.NumberHooks.Kind
#print axioms JsProof.Test262.NumberHooks.Event
#print axioms JsProof.Test262.NumberHooks.Log
#print axioms JsProof.Test262.NumberHooks.Memory
#print axioms JsProof.Test262.NumberHooks.Reply
#print axioms JsProof.Test262.NumberHooks.Result
#print axioms JsProof.Test262.NumberHooks.key
#print axioms JsProof.Test262.NumberHooks.empty
#print axioms JsProof.Test262.NumberHooks.root
#print axioms JsProof.Test262.NumberHooks.constructorKey
#print axioms JsProof.Test262.NumberHooks.prototypeKey
#print axioms JsProof.Test262.NumberHooks.errProto
#print axioms JsProof.Test262.NumberHooks.errCtor
#print axioms JsProof.Test262.NumberHooks.harnessError
#print axioms JsProof.Test262.NumberHooks.nativeError
#print axioms JsProof.Test262.NumberHooks.put
#print axioms JsProof.Test262.NumberHooks.literal
#print axioms JsProof.Test262.NumberHooks.initial
#print axioms JsProof.Test262.NumberHooks.record
#print axioms JsProof.Test262.NumberHooks.Body.reply
#print axioms JsProof.Test262.NumberHooks.inert
#print axioms JsProof.Test262.NumberHooks.tags
#print axioms JsProof.Test262.NumberHooks.dispatch
#print axioms JsProof.Test262.NumberHooks.conversion
#print axioms JsProof.Test262.NumberHooks.ops
#print axioms JsProof.Test262.NumberHooks.attempt
#print axioms JsProof.Test262.NumberHooks.Coerced
#print axioms JsProof.Test262.NumberHooks.attempt_iff
#print axioms JsProof.Test262.NumberHooks.Coerced.unique
#print axioms JsProof.Test262.NumberHooks.receiver
#print axioms JsProof.Test262.NumberHooks.inherited
#print axioms JsProof.Test262.NumberHooks.fresh_result
#print axioms JsProof.Test262.NumberHooks.raised
#print axioms JsProof.Test262.NumberHooks.order
#print axioms JsProof.Test262.NumberHooks.count
#print axioms JsProof.Test262.NumberHooks.allocated
#print axioms JsProof.Test262.NumberHooks.trace
#print axioms JsProof.Test262.NumberHooks.Traced
#print axioms JsProof.Test262.NumberHooks.inherited_trace
#print axioms JsProof.Test262.NumberHooks.fresh_trace
#print axioms JsProof.Test262.NumberHooks.exact_trace
#print axioms JsProof.Test262.NumberHooks.Coerced.effects
#print axioms JsProof.Test262.NumberHooks.first_throw
#print axioms JsProof.Test262.NumberHooks.Returns
#print axioms JsProof.Test262.NumberHooks.returns
#print axioms JsProof.Test262.NumberHooks.returns_iff
#print axioms JsProof.Test262.NumberHooks.Returns.effects
#print axioms JsProof.Test262.NumberHooks.denied
#print axioms JsProof.Test262.NumberHooks.Native
#print axioms JsProof.Test262.NumberHooks.Denied
#print axioms JsProof.Test262.NumberHooks.denied_iff
#print axioms JsProof.Test262.NumberHooks.calls
#print axioms JsProof.Test262.NumberHooks.Denied.once
#print axioms JsProof.Test262.NumberHooks.Invocation
#print axioms JsProof.Test262.NumberHooks.first
#print axioms JsProof.Test262.NumberHooks.second
#print axioms JsProof.Test262.NumberHooks.Site.method
#print axioms JsProof.Test262.NumberHooks.requests
#print axioms JsProof.Test262.NumberHooks.Create
#print axioms JsProof.Test262.NumberHooks.resume
#print axioms JsProof.Test262.NumberHooks.invoke
#print axioms JsProof.Test262.NumberHooks.no_box
#print axioms JsProof.Test262.NumberHooks.Throws
#print axioms JsProof.Test262.NumberHooks.Executes
#print axioms JsProof.Test262.NumberHooks.Executes.unique
#print axioms JsProof.Test262.NumberHooks.Executes.no_wrapper
#print axioms JsProof.Test262.NumberHooks.seed
#print axioms JsProof.Test262.NumberHooks.leftExit
#print axioms JsProof.Test262.NumberHooks.rightExit
#print axioms JsProof.Test262.NumberHooks.finalHeap
#print axioms JsProof.Test262.NumberHooks.four
#print axioms JsProof.Test262.NumberHooks.four_log
#print axioms JsProof.Test262.NumberHooks.Program
#print axioms JsProof.Test262.NumberHooks.approved
#print axioms JsProof.Test262.NumberHooks.Runs
#print axioms JsProof.Test262.NumberHooks.approved_iff
#print axioms JsProof.Test262.NumberHooks.Post
#print axioms JsProof.Test262.NumberHooks.Runs.post
#print axioms JsProof.Test262.NumberHooks.lex
#print axioms JsProof.Test262.NumberHooks.Read.Terms
#print axioms JsProof.Test262.NumberHooks.Read.Parser
#print axioms JsProof.Test262.NumberHooks.Read.expression
#print axioms JsProof.Test262.NumberHooks.Read.method
#print axioms JsProof.Test262.NumberHooks.Read.hook
#print axioms JsProof.Test262.NumberHooks.Read.ignored
#print axioms JsProof.Test262.NumberHooks.Read.pair
#print axioms JsProof.Test262.NumberHooks.Read.methods
#print axioms JsProof.Test262.NumberHooks.Read.declare
#print axioms JsProof.Test262.NumberHooks.Read.call
#print axioms JsProof.Test262.NumberHooks.Read.same
#print axioms JsProof.Test262.NumberHooks.Read.caught
#print axioms JsProof.Test262.NumberHooks.Read.fail
#print axioms JsProof.Test262.NumberHooks.Read.block
#print axioms JsProof.Test262.NumberHooks.Read.callback
#print axioms JsProof.Test262.NumberHooks.Read.parseAll
#print axioms JsProof.Test262.NumberHooks.parse
#print axioms JsProof.Test262.NumberHooks.Pass
#print axioms JsProof.Test262.NumberHooks.verified
#print axioms JsProof.Test262.NumberHooks.Pass.replay
#print axioms JsProof.Test262.NumberHooks.Pass.effects
