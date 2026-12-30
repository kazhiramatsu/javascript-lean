import Test262HarnessGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessGlobal.Tests

open JsProof.Values


def inspect (mode : Helper) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect .thisObject "var gO=fnGlobalObject();assert(typeof gO==='object');assert.sameValue(gO,this);" = some true := by kernel_rfl
example : inspect .intrinsic "var gO=fnGlobalObject();assert(typeof gO==='object');assert.sameValue(gO,this);" = some false := by kernel_rfl
example : inspect .thisObject "var gO=fnGlobalObject();assert(typeof gO==='function');assert.sameValue(gO,this);" = some false := by kernel_rfl
example : inspect .thisObject "var gO=fnGlobalObject();assert(typeof gO==='object');assert.sameValue(gO,undefined);" = none := by kernel_rfl
example : inspect .intrinsic "var intrinsicArray=getWellKnownIntrinsicObject('%Array%');assert(Object.is(Array,intrinsicArray));assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%NotSoWellKnownIntrinsicObject%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');});" = some true := by kernel_rfl
example : inspect .thisObject "var intrinsicArray=getWellKnownIntrinsicObject('%Array%');assert(Object.is(Array,intrinsicArray));assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%NotSoWellKnownIntrinsicObject%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');});" = some false := by kernel_rfl
example : inspect .intrinsic "var intrinsicArray=getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');assert(Object.is(Array,intrinsicArray));assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%NotSoWellKnownIntrinsicObject%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');});" = some false := by kernel_rfl
example : inspect .intrinsic "var intrinsicArray=getWellKnownIntrinsicObject('%Array%');assert(Object.is(Array,intrinsicArray));assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%Array%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');});" = some false := by kernel_rfl
example : inspect .intrinsic "var intrinsicArray=getWellKnownIntrinsicObject('%Array%');assert(Object.is(Array,intrinsicArray));assert.throws(TypeError,function(){getWellKnownIntrinsicObject('%NotSoWellKnownIntrinsicObject%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');});" = none := by kernel_rfl
example : inspect .intrinsic "var intrinsicArray=getWellKnownIntrinsicObject('%Array%');assert(Object.is(Array,intrinsicArray));assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%NotSoWellKnownIntrinsicObject%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%SomeOtherThing%');});" = none := by kernel_rfl
example : inspect .intrinsic "var intrinsicArray=getWellKnownIntrinsicObject('%Array%');assert(Object.is(Array,intrinsicArray));assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%NotSoWellKnownIntrinsicObject%');});assert.throws(Test262Error,function(){getWellKnownIntrinsicObject('%AsyncFromSyncIteratorPrototype%');});;" = none := by kernel_rfl

end JsProof.Test262.HarnessGlobal.Tests

#print axioms JsProof.Test262.HarnessGlobal.lex
#print axioms JsProof.Test262.HarnessGlobal.Helper
#print axioms JsProof.Test262.HarnessGlobal.Query
#print axioms JsProof.Test262.HarnessGlobal.Query.name
#print axioms JsProof.Test262.HarnessGlobal.Program
#print axioms JsProof.Test262.HarnessGlobal.root
#print axioms JsProof.Test262.HarnessGlobal.ctor
#print axioms JsProof.Test262.HarnessGlobal.base
#print axioms JsProof.Test262.HarnessGlobal.noBox
#print axioms JsProof.Test262.HarnessGlobal.dynamic_call
#print axioms JsProof.Test262.HarnessGlobal.helperState
#print axioms JsProof.Test262.HarnessGlobal.after
#print axioms JsProof.Test262.HarnessGlobal.GlobalRun
#print axioms JsProof.Test262.HarnessGlobal.global_iff
#print axioms JsProof.Test262.HarnessGlobal.names
#print axioms JsProof.Test262.HarnessGlobal.generated
#print axioms JsProof.Test262.HarnessGlobal.Answer
#print axioms JsProof.Test262.HarnessGlobal.lookup
#print axioms JsProof.Test262.HarnessGlobal.answer
#print axioms JsProof.Test262.HarnessGlobal.first_hit
#print axioms JsProof.Test262.HarnessGlobal.projected
#print axioms JsProof.Test262.HarnessGlobal.helper_inputs
#print axioms JsProof.Test262.HarnessGlobal.Initializer
#print axioms JsProof.Test262.HarnessGlobal.evaluated
#print axioms JsProof.Test262.HarnessGlobal.present
#print axioms JsProof.Test262.HarnessGlobal.reason
#print axioms JsProof.Test262.HarnessGlobal.declared
#print axioms JsProof.Test262.HarnessGlobal.allocated
#print axioms JsProof.Test262.HarnessGlobal.catcher
#print axioms JsProof.Test262.HarnessGlobal.Rejected
#print axioms JsProof.Test262.HarnessGlobal.two_rejections
#print axioms JsProof.Test262.HarnessGlobal.ReadArray
#print axioms JsProof.Test262.HarnessGlobal.present_iff
#print axioms JsProof.Test262.HarnessGlobal.TableRun
#print axioms JsProof.Test262.HarnessGlobal.exists_reason
#print axioms JsProof.Test262.HarnessGlobal.table_iff
#print axioms JsProof.Test262.HarnessGlobal.errors_differ
#print axioms JsProof.Test262.HarnessGlobal.Decode.query
#print axioms JsProof.Test262.HarnessGlobal.Decode.bad
#print axioms JsProof.Test262.HarnessGlobal.parse
#print axioms JsProof.Test262.HarnessGlobal.approved
#print axioms JsProof.Test262.HarnessGlobal.Runs
#print axioms JsProof.Test262.HarnessGlobal.approved_iff
#print axioms JsProof.Test262.HarnessGlobal.Pass
#print axioms JsProof.Test262.HarnessGlobal.verified
#print axioms JsProof.Test262.HarnessGlobal.Pass.replay
