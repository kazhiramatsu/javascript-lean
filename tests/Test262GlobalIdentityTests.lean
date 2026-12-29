import Test262GlobalIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalIdentity.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map (approved false)
example : approved true (.readonly .undef 99) = true := by kernel_rfl
example : approved true (.alias .call) = false := by kernel_rfl
example : Program.result (.save .number 7) = GlobalPrimitive.num 7 := by kernel_rfl
example : ((lex "assert.throws(TypeError,function(){NaN=13;});").toOption.bind parse).map (approved true) = some true := by kernel_rfl

example : inspect "var numBak=Number;try{Number=7;}finally{Number=numBak;}" = some true := by kernel_rfl
example : inspect "var objBak=Object;try{Object=99;}finally{Object=objBak;}" = some true := by kernel_rfl
example : inspect "var global=this;assert.throws(TypeError,function(){global();});" = some true := by kernel_rfl
example : inspect "var global=this;assert.throws(TypeError,function(){new global;});" = some true := by kernel_rfl
example : inspect "var global=this;assert.throws(TypeError,function(){new global();});" = some true := by kernel_rfl
example : inspect "assert.sameValue(this,globalThis);assert.sameValue(globalThis.globalThis,globalThis);assert.sameValue(Number,globalThis.Number);var globalVariable={};assert.sameValue(globalVariable,globalThis.globalVariable);" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){NaN=13;});" = some false := by kernel_rfl
example : inspect "var numBak=Number;try{Number=7;}catch{Number=numBak;}" = none := by kernel_rfl
example : inspect "var objBak=Object;try{Object=99;}finally{Number=objBak;}" = none := by kernel_rfl
example : inspect "var global=this;assert.throws(TypeError,function(){global(1);});" = none := by kernel_rfl
example : inspect "var global=Object;assert.throws(TypeError,function(){new global();});" = none := by kernel_rfl
example : inspect "assert.sameValue(this,globalThis);assert.sameValue(globalThis.globalThis,globalThis);assert.sameValue(Number,globalThis.NaN);var globalVariable={};assert.sameValue(globalVariable,globalThis.globalVariable);" = none := by kernel_rfl
example : inspect "assert.sameValue(this,globalThis);assert.sameValue(globalThis.globalThis,globalThis);assert.sameValue(garbage,globalThis.garbage);var globalVariable={};assert.sameValue(globalVariable,globalThis.globalVariable);" = some false := by kernel_rfl
example : inspect "assert.sameValue(this,globalThis);assert.sameValue(globalThis.globalThis,globalThis);assert.sameValue(Number,globalThis.Number);var globalVariable={};assert.sameValue(globalVariable,globalThis.globalVariable);global();" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Math=13;});" = none := by kernel_rfl

end JsProof.Test262.GlobalIdentity.Tests

#print axioms JsProof.Test262.GlobalIdentity.V
#print axioms JsProof.Test262.GlobalIdentity.Own
#print axioms JsProof.Test262.GlobalIdentity.Own.load
#print axioms JsProof.Test262.GlobalIdentity.Own.preserve
#print axioms JsProof.Test262.GlobalIdentity.Wrote
#print axioms JsProof.Test262.GlobalIdentity.Own.store
#print axioms JsProof.Test262.GlobalIdentity.Wrote.result
#print axioms JsProof.Test262.GlobalIdentity.finalize
#print axioms JsProof.Test262.GlobalIdentity.cleanup
#print axioms JsProof.Test262.GlobalIdentity.Restored
#print axioms JsProof.Test262.GlobalIdentity.restore
#print axioms JsProof.Test262.GlobalIdentity.global
#print axioms JsProof.Test262.GlobalIdentity.variableKey
#print axioms JsProof.Test262.GlobalIdentity.standardIds
#print axioms JsProof.Test262.GlobalIdentity.unresolved
#print axioms JsProof.Test262.GlobalIdentity.initial
#print axioms JsProof.Test262.GlobalIdentity.declared
#print axioms JsProof.Test262.GlobalIdentity.start
#print axioms JsProof.Test262.GlobalIdentity.declared_var
#print axioms JsProof.Test262.GlobalIdentity.standard_own
#print axioms JsProof.Test262.GlobalIdentity.Reads
#print axioms JsProof.Test262.GlobalIdentity.Same
#print axioms JsProof.Test262.GlobalIdentity.Visible
#print axioms JsProof.Test262.GlobalIdentity.visible
#print axioms JsProof.Test262.GlobalIdentity.target
#print axioms JsProof.Test262.GlobalIdentity.refused_new
#print axioms JsProof.Test262.GlobalIdentity.refused_call
#print axioms JsProof.Test262.GlobalIdentity.Form
#print axioms JsProof.Test262.GlobalIdentity.globalObject
#print axioms JsProof.Test262.GlobalIdentity.unbound
#print axioms JsProof.Test262.GlobalIdentity.Disabled
#print axioms JsProof.Test262.GlobalIdentity.ordinaryCalls
#print axioms JsProof.Test262.GlobalIdentity.ordinaryNews
#print axioms JsProof.Test262.GlobalIdentity.attempt
#print axioms JsProof.Test262.GlobalIdentity.attempt_fails
#print axioms JsProof.Test262.GlobalIdentity.disabled
#print axioms JsProof.Test262.GlobalIdentity.Intrinsic
#print axioms JsProof.Test262.GlobalIdentity.Intrinsic.name
#print axioms JsProof.Test262.GlobalIdentity.Intrinsic.copy
#print axioms JsProof.Test262.GlobalIdentity.setup
#print axioms JsProof.Test262.GlobalIdentity.editable
#print axioms JsProof.Test262.GlobalIdentity.backed_up
#print axioms JsProof.Test262.GlobalIdentity.Program
#print axioms JsProof.Test262.GlobalIdentity.Program.strictOnly
#print axioms JsProof.Test262.GlobalIdentity.Program.result
#print axioms JsProof.Test262.GlobalIdentity.Program.ready
#print axioms JsProof.Test262.GlobalIdentity.approved
#print axioms JsProof.Test262.GlobalIdentity.Executed
#print axioms JsProof.Test262.GlobalIdentity.executes_iff
#print axioms JsProof.Test262.GlobalIdentity.Runs
#print axioms JsProof.Test262.GlobalIdentity.approved_iff
#print axioms JsProof.Test262.GlobalIdentity.lex
#print axioms JsProof.Test262.GlobalIdentity.throwsStart
#print axioms JsProof.Test262.GlobalIdentity.throwsEnd
#print axioms JsProof.Test262.GlobalIdentity.readonly
#print axioms JsProof.Test262.GlobalIdentity.alias
#print axioms JsProof.Test262.GlobalIdentity.assignment
#print axioms JsProof.Test262.GlobalIdentity.equality
#print axioms JsProof.Test262.GlobalIdentity.pairs
#print axioms JsProof.Test262.GlobalIdentity.compare
#print axioms JsProof.Test262.GlobalIdentity.parse
#print axioms JsProof.Test262.GlobalIdentity.Pass
#print axioms JsProof.Test262.GlobalIdentity.verified
#print axioms JsProof.Test262.GlobalIdentity.Pass.replay
#print axioms JsProof.Test262.GlobalIdentity.Pass.restore
