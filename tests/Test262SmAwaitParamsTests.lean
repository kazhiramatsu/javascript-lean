import Test262SmAwaitParams
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmAwaitParams.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testNoException(\"function f(a=await){}\");testAwaitInDefaultExprOfAsyncFunc(\"async function f(a=await){}\");testNoException(\"async function* f(a=async()=>{await 1;}){}\");testAwaitInDefaultExprOfAsyncFunc(\"async (a=await)=>{}\");testAwaitInDefaultExprOfAsyncFunc(\"let f=async function*(a=await){}\");testNoException(\"async(a=function(a=await){})=>{}\");testAwaitInDefaultExprOfAsyncFunc(\"async function* f(){let a=async function(a=await){};}\");testAwaitInDefaultExprOfAsyncFunc(\"function f(){a=async function*(a=await){};}\");}" = some true := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};}" = some false := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testAwaitInDefaultExprOfAsyncFunc(\"function f(a=await){}\");}" = some false := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testNoException(\"async function* f(a=await){}\");}" = some false := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testAwaitInDefaultExprOfAsyncFunc(\"async\\n(a=await)=>{}\");}" = none := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testNoException(\"async (a=await)\\n=>{}\");}" = none := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testAwaitInDefaultExprOfAsyncFunc(\"async function f(a=await){} extra\");}" = none := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testAwaitInDefaultExprOfAsyncFunc(\"async function f() { await\\n1; }\");}" = none := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testAwaitInDefaultExprOfAsyncFunc(\"async function g(a=await){}\");}" = none := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>(0,eval)(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testNoException(\"function f(a=await){}\");}" = none := by kernel_rfl
example : inspect "test(); function test(){let testAwaitInDefaultExprOfAsyncFunc=(code)=>{assert.throws(SyntaxError,()=>eval(code),\"await expression can't be used in parameter\");};let testNoException=(code)=>{eval(code);};testAwaitInDefaultExprOfAsyncFunc(\"async function f(){ a = async function*(a=await){} }\");}" = none := by kernel_rfl

end JsProof.Test262.SmAwaitParams.Tests

#print axioms JsProof.Test262.SmAwaitParams.Flavor
#print axioms JsProof.Test262.SmAwaitParams.Flavor.asyncBody
#print axioms JsProof.Test262.SmAwaitParams.Flavor.parameter
#print axioms JsProof.Test262.SmAwaitParams.Use
#print axioms JsProof.Test262.SmAwaitParams.Goal
#print axioms JsProof.Test262.SmAwaitParams.Goal.allowed
#print axioms JsProof.Test262.SmAwaitParams.Legal
#print axioms JsProof.Test262.SmAwaitParams.Legal.computes
#print axioms JsProof.Test262.SmAwaitParams.allowed_iff
#print axioms JsProof.Test262.SmAwaitParams.resets
#print axioms JsProof.Test262.SmAwaitParams.inherits
#print axioms JsProof.Test262.SmAwaitParams.body_boundary
#print axioms JsProof.Test262.SmAwaitParams.no_regexp
#print axioms JsProof.Test262.SmAwaitParams.ordinary_division
#print axioms JsProof.Test262.SmAwaitParams.Form
#print axioms JsProof.Test262.SmAwaitParams.Code
#print axioms JsProof.Test262.SmAwaitParams.Code.valid
#print axioms JsProof.Test262.SmAwaitParams.valid_iff
#print axioms JsProof.Test262.SmAwaitParams.invalid_iff
#print axioms JsProof.Test262.SmAwaitParams.lex
#print axioms JsProof.Test262.SmAwaitParams.opening
#print axioms JsProof.Test262.SmAwaitParams.parameters
#print axioms JsProof.Test262.SmAwaitParams.layer
#print axioms JsProof.Test262.SmAwaitParams.classify
#print axioms JsProof.Test262.SmAwaitParams.decode
#print axioms JsProof.Test262.SmAwaitParams.decoded
#print axioms JsProof.Test262.SmAwaitParams.label
#print axioms JsProof.Test262.SmAwaitParams.start
#print axioms JsProof.Test262.SmAwaitParams.Input
#print axioms JsProof.Test262.SmAwaitParams.Program
#print axioms JsProof.Test262.SmAwaitParams.calls
#print axioms JsProof.Test262.SmAwaitParams.parse
#print axioms JsProof.Test262.SmAwaitParams.Location
#print axioms JsProof.Test262.SmAwaitParams.location
#print axioms JsProof.Test262.SmAwaitParams.Store
#print axioms JsProof.Test262.SmAwaitParams.initial
#print axioms JsProof.Test262.SmAwaitParams.Store.Ready
#print axioms JsProof.Test262.SmAwaitParams.descriptor
#print axioms JsProof.Test262.SmAwaitParams.Store.install
#print axioms JsProof.Test262.SmAwaitParams.Store.advance
#print axioms JsProof.Test262.SmAwaitParams.Store.result
#print axioms JsProof.Test262.SmAwaitParams.Reader
#print axioms JsProof.Test262.SmAwaitParams.decodeFor
#print axioms JsProof.Test262.SmAwaitParams.engine
#print axioms JsProof.Test262.SmAwaitParams.closed
#print axioms JsProof.Test262.SmAwaitParams.unknown
#print axioms JsProof.Test262.SmAwaitParams.Store.Ready.after
#print axioms JsProof.Test262.SmAwaitParams.Store.size
#print axioms JsProof.Test262.SmAwaitParams.Store.retains
#print axioms JsProof.Test262.SmAwaitParams.Store.direct
#print axioms JsProof.Test262.SmAwaitParams.Store.indirect
#print axioms JsProof.Test262.SmAwaitParams.Checked
#print axioms JsProof.Test262.SmAwaitParams.checked_iff
#print axioms JsProof.Test262.SmAwaitParams.validInput
#print axioms JsProof.Test262.SmAwaitParams.Executes
#print axioms JsProof.Test262.SmAwaitParams.executes_iff
#print axioms JsProof.Test262.SmAwaitParams.Executes.after
#print axioms JsProof.Test262.SmAwaitParams.Executes.reached
#print axioms JsProof.Test262.SmAwaitParams.approved
#print axioms JsProof.Test262.SmAwaitParams.Runs
#print axioms JsProof.Test262.SmAwaitParams.approved_iff
#print axioms JsProof.Test262.SmAwaitParams.Pass
#print axioms JsProof.Test262.SmAwaitParams.verified
#print axioms JsProof.Test262.SmAwaitParams.Pass.replay
