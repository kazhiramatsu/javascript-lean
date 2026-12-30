import Test262AsyncLines
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncLines.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example (s : Bool) : observed s .declaration = true :=
  (detected _ _).mpr (caught ..)
example : observes true (.joined .arrow) = false := by kernel_rfl
example : observes false (.joined .declaration) = false := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync\nvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\rvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync\rvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\r\nvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync\r\nvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async /*\n*/ value=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync /*\n*/ value=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async //test\nvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync //test\nvalue=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async value=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync value=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async value=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync value=>{}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync\nfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\rfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync\rfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\r\nfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync\r\nfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async /*\n*/ function foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync /*\n*/ function foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async //test\nfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync //test\nfunction foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async function foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync function foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async function foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync function foo(){}});" = some true := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async value=>{}});" = some false := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync value=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async/*x*/value=>{}});" = some false := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync/*x*/value=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async function foo(){}});" = some false := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync function foo(){}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async/*x*/function foo(){}});" = some false := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061sync/*x*/function foo(){}});" = none := by kernel_rfl
example : inspect false "async/**/function\nfoo(\n)\n{ }\nassert(foo instanceof Function);" = some true := by kernel_rfl
example : inspect false "(async function\nfoo(){ }.prototype)" = some true := by kernel_rfl
example : inspect true "async/**/function\nfoo(\n)\n{ }\nassert(foo instanceof Function);" = some false := by kernel_rfl
example : inspect true "(async function\nfoo(){ }.prototype)" = some false := by kernel_rfl
example : inspect true "var AsyncFunction=getWellKnownIntrinsicObject(\"%AsyncFunction%\");\nassert.sameValue(Object.getPrototypeOf(async ()=>{}),AsyncFunction.prototype);" = some true := by kernel_rfl
example : inspect false "var AsyncFunction=getWellKnownIntrinsicObject(\"%AsyncFunction%\");\nassert.sameValue(Object.getPrototypeOf(async ()=>{}),AsyncFunction.prototype);" = some false := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nyield=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nawait=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nx\n=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nx/*\r*/=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){async\nx =>{} p});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){\\u0061syncd\nvalue=>{}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){as\\u0079nc\nfunction foo(){}});" = none := by kernel_rfl
example : inspect false "assert.throws(ReferenceError,function(){asyncx\nfunction foo(){}});" = none := by kernel_rfl
example : inspect false "assert.throws(TypeError,function(){async\nvalue=>{}});" = none := by kernel_rfl
example : inspect false "async/*\n*/function\nfoo(\n)\n{ }\nassert(foo instanceof Function);" = none := by kernel_rfl
example : inspect false "async/**/ functionx\nfoo(\n)\n{ }\nassert(foo instanceof Function);" = none := by kernel_rfl
example : inspect false "\\u0061sync/**/function\nfoo(\n)\n{ }\nassert(foo instanceof Function);" = none := by kernel_rfl
example : inspect false "async/**/function\nfoo(\n)\n{ }\nassert(x instanceof Function);" = none := by kernel_rfl
example : inspect false "(async function\nfoo(){ }.constructor)" = none := by kernel_rfl
example : inspect false "(async function\nfoo()(){ }.prototype)" = none := by kernel_rfl
example : inspect false "(async function\nfoo(){ }.prototype);" = none := by kernel_rfl
example : inspect true "var AsyncFunction=getWellKnownIntrinsicObject(\"%GeneratorFunction%\");\nassert.sameValue(Object.getPrototypeOf(async ()=>{}),AsyncFunction.prototype);" = none := by kernel_rfl
example : inspect true "var AsyncFunction=getWellKnownIntrinsicObject(\"%AsyncFunction%\");\nassert.sameValue(Object.getPrototypeOf(async\n()=>{}),AsyncFunction.prototype);" = none := by kernel_rfl
example : inspect true "var AsyncFunction=getWellKnownIntrinsicObject(\"%AsyncFunction%\");\nassert.sameValue(Object.getPrototypeOf(async ()\n=>{}),AsyncFunction.prototype);" = none := by kernel_rfl
example : inspect true "var AsyncFunction=getWellKnownIntrinsicObject(\"%AsyncFunction%\");\nassert.sameValue(Object.getPrototypeOf(async ()=>{}),Object.prototype);" = none := by kernel_rfl
example : inspect true "var AsyncFunction=getWellKnownIntrinsicObject(\"%AsyncFunction%\");\nassert.sameValue(Object.getOwnPropertyNames(async ()=>{}),AsyncFunction.prototype);" = none := by kernel_rfl

end JsProof.Test262.AsyncLines.Tests

#print axioms JsProof.Test262.AsyncLines.Tail
#print axioms JsProof.Test262.AsyncLines.scope
#print axioms JsProof.Test262.AsyncLines.prepared
#print axioms JsProof.Test262.AsyncLines.context
#print axioms JsProof.Test262.AsyncLines.first
#print axioms JsProof.Test262.AsyncLines.hoist
#print axioms JsProof.Test262.AsyncLines.missing
#print axioms JsProof.Test262.AsyncLines.short
#print axioms JsProof.Test262.AsyncLines.observed
#print axioms JsProof.Test262.AsyncLines.Caught
#print axioms JsProof.Test262.AsyncLines.caught
#print axioms JsProof.Test262.AsyncLines.detected
#print axioms JsProof.Test262.AsyncLines.fresh
#print axioms JsProof.Test262.AsyncLines.shape
#print axioms JsProof.Test262.AsyncLines.made
#print axioms JsProof.Test262.AsyncLines.property
#print axioms JsProof.Test262.AsyncLines.declare
#print axioms JsProof.Test262.AsyncLines.instanceResult
#print axioms JsProof.Test262.AsyncLines.localName
#print axioms JsProof.Test262.AsyncLines.globalName
#print axioms JsProof.Test262.AsyncLines.helper
#print axioms JsProof.Test262.AsyncLines.arrowResult
#print axioms JsProof.Test262.AsyncLines.arrow
#print axioms JsProof.Test262.AsyncLines.Program
#print axioms JsProof.Test262.AsyncLines.Program.needsHelper
#print axioms JsProof.Test262.AsyncLines.closes
#print axioms JsProof.Test262.AsyncLines.tight_no_throw
#print axioms JsProof.Test262.AsyncLines.joinedResult
#print axioms JsProof.Test262.AsyncLines.joined_normal
#print axioms JsProof.Test262.AsyncLines.observes
#print axioms JsProof.Test262.AsyncLines.Success
#print axioms JsProof.Test262.AsyncLines.checked
#print axioms JsProof.Test262.AsyncLines.approved
#print axioms JsProof.Test262.AsyncLines.Runs
#print axioms JsProof.Test262.AsyncLines.approved_iff
#print axioms JsProof.Test262.AsyncLines.escaped
#print axioms JsProof.Test262.AsyncLines.read
#print axioms JsProof.Test262.AsyncLines.lex
#print axioms JsProof.Test262.AsyncLines.scanned
#print axioms JsProof.Test262.AsyncLines.Read.routine
#print axioms JsProof.Test262.AsyncLines.Read.following
#print axioms JsProof.Test262.AsyncLines.Read.assertion
#print axioms JsProof.Test262.AsyncLines.Read.property
#print axioms JsProof.Test262.AsyncLines.Read.declaration
#print axioms JsProof.Test262.AsyncLines.Read.intrinsic
#print axioms JsProof.Test262.AsyncLines.parse
#print axioms JsProof.Test262.AsyncLines.Pass
#print axioms JsProof.Test262.AsyncLines.verified
#print axioms JsProof.Test262.AsyncLines.Pass.replay
