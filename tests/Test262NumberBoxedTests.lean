import Test262NumberBoxed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumberBoxed.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : Box.result (.number none) = .posZero := by kernel_rfl
example : Box.result (.number (some .undef)) = .nan := by kernel_rfl
example : Box.result (.number (some .null)) = .posZero := by kernel_rfl
example : Box.result (.number (some (.bool true))) = Number.ofNat 1 := by kernel_rfl
example : inspect "assert.sameValue(Number(new Number(void 0)),NaN);assert.sameValue(Number(new Boolean(false)),+0);assert.sameValue(Number(new Number()),0);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Number(new Array(2,4,8,16,32)),NaN);" = some true := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 9;},toString:function(){return \"4\";},valueOf:function(){return \"21\";}};assert.sameValue(Number(myobj1),21);" = some true := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 4;}};assert.sameValue(Number(myobj1),NaN);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Number(new Array(0,9)),NaN);" = some true := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 9;},toString:function(){return \"4\";},valueOf:function(){return \"21\";}};assert.sameValue(Number(myobj1),4);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number(new Number()),NaN);assert.sameValue(Number(new Boolean(false)),+0);assert.sameValue(Number(new Number()),0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number(new Number(void 0)),NaN);assert.sameValue(Number(new Boolean(true)),+0);assert.sameValue(Number(new Number()),0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number(new Array(2)),NaN);" = none := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 9;},toString:function(){return \"4\";},valueOf:function(){return \"21\";}};assert.sameValue(Number(myobj2),21);" = none := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 4;}};assert.sameValue(Number(myobj1),NaN);var myobj1={ToNumber:function(){return 4;}};assert.sameValue(Number(myobj1),NaN);" = none := by kernel_rfl
example : inspect "var myobj1={tonumber:function(){return 9;},toString:function(){return \"4\";},valueOf:function(){return \"21\";}};assert.sameValue(Number(myobj1),21);" = none := by kernel_rfl
example : inspect "var myobj1={ToNumber:function(){return 4;}};assert.sameValue(Number(myobj1),4);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Number(new Array(2,4,8,16,32)),NaN);true;" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.NumberBoxed.Tests

#print axioms JsProof.Test262.NumberBoxed.Arg
#print axioms JsProof.Test262.NumberBoxed.Arg.value
#print axioms JsProof.Test262.NumberBoxed.Arg.number
#print axioms JsProof.Test262.NumberBoxed.codec
#print axioms JsProof.Test262.NumberBoxed.Arg.converted
#print axioms JsProof.Test262.NumberBoxed.Box
#print axioms JsProof.Test262.NumberBoxed.Box.payload
#print axioms JsProof.Test262.NumberBoxed.Box.result
#print axioms JsProof.Test262.NumberBoxed.Box.method
#print axioms JsProof.Test262.NumberBoxed.Memory
#print axioms JsProof.Test262.NumberBoxed.inert
#print axioms JsProof.Test262.NumberBoxed.proto
#print axioms JsProof.Test262.NumberBoxed.origin
#print axioms JsProof.Test262.NumberBoxed.instanceObject
#print axioms JsProof.Test262.NumberBoxed.placed
#print axioms JsProof.Test262.NumberBoxed.Box.slots
#print axioms JsProof.Test262.NumberBoxed.conversion
#print axioms JsProof.Test262.NumberBoxed.ops
#print axioms JsProof.Test262.NumberBoxed.Extracted
#print axioms JsProof.Test262.NumberBoxed.Box.extract
#print axioms JsProof.Test262.NumberBoxed.own_data
#print axioms JsProof.Test262.NumberBoxed.Unboxed
#print axioms JsProof.Test262.NumberBoxed.unboxed
#print axioms JsProof.Test262.NumberBoxed.unboxed_iff
#print axioms JsProof.Test262.NumberBoxed.Dense.entries
#print axioms JsProof.Test262.NumberBoxed.Dense.arrayProto
#print axioms JsProof.Test262.NumberBoxed.Dense.start
#print axioms JsProof.Test262.NumberBoxed.Dense.make
#print axioms JsProof.Test262.NumberBoxed.Dense.created
#print axioms JsProof.Test262.NumberBoxed.Dense.target
#print axioms JsProof.Test262.NumberBoxed.Dense.primitive
#print axioms JsProof.Test262.NumberBoxed.Dense.join
#print axioms JsProof.Test262.NumberBoxed.Dense.dispatch
#print axioms JsProof.Test262.NumberBoxed.Dense.convert
#print axioms JsProof.Test262.NumberBoxed.Dense.options
#print axioms JsProof.Test262.NumberBoxed.Dense.Made
#print axioms JsProof.Test262.NumberBoxed.Dense.made_iff
#print axioms JsProof.Test262.NumberBoxed.Dense.joined
#print axioms JsProof.Test262.NumberBoxed.Dense.numbered
#print axioms JsProof.Test262.NumberBoxed.Dense.arguments
#print axioms JsProof.Test262.NumberBoxed.Dense.built
#print axioms JsProof.Test262.NumberBoxed.Dense.heap
#print axioms JsProof.Test262.NumberBoxed.Dense.spelling
#print axioms JsProof.Test262.NumberBoxed.Dense.Finished
#print axioms JsProof.Test262.NumberBoxed.Dense.execute
#print axioms JsProof.Test262.NumberBoxed.Dense.execute_iff
#print axioms JsProof.Test262.NumberBoxed.Dense.prepared
#print axioms JsProof.Test262.NumberBoxed.Dense.joined_text
#print axioms JsProof.Test262.NumberBoxed.Dense.all_indices
#print axioms JsProof.Test262.NumberBoxed.Dense.dispatched
#print axioms JsProof.Test262.NumberBoxed.Dense.represented
#print axioms JsProof.Test262.NumberBoxed.Dense.vector
#print axioms JsProof.Test262.NumberBoxed.Dense.output
#print axioms JsProof.Test262.NumberBoxed.Dense.output_iff
#print axioms JsProof.Test262.NumberBoxed.Input
#print axioms JsProof.Test262.NumberBoxed.Check
#print axioms JsProof.Test262.NumberBoxed.Program
#print axioms JsProof.Test262.NumberBoxed.agrees
#print axioms JsProof.Test262.NumberBoxed.Success
#print axioms JsProof.Test262.NumberBoxed.agrees_iff
#print axioms JsProof.Test262.NumberBoxed.approved
#print axioms JsProof.Test262.NumberBoxed.Runs
#print axioms JsProof.Test262.NumberBoxed.approved_iff
#print axioms JsProof.Test262.NumberBoxed.Runs.order
#print axioms JsProof.Test262.NumberBoxed.Read.argument
#print axioms JsProof.Test262.NumberBoxed.Read.entries
#print axioms JsProof.Test262.NumberBoxed.Read.constructed
#print axioms JsProof.Test262.NumberBoxed.Read.result
#print axioms JsProof.Test262.NumberBoxed.Read.part
#print axioms JsProof.Test262.NumberBoxed.Read.checks
#print axioms JsProof.Test262.NumberBoxed.lex
#print axioms JsProof.Test262.NumberBoxed.parse
#print axioms JsProof.Test262.NumberBoxed.Pass
#print axioms JsProof.Test262.NumberBoxed.verified
#print axioms JsProof.Test262.NumberBoxed.Pass.replay
#print axioms JsProof.Test262.NumberBoxed.Pass.values
