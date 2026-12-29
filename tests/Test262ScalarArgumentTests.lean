import Test262ScalarArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ScalarArgument.Tests

open JsProof.Values

def inspect (s : String) := ((lex s).toOption.bind parse).map (fun p => (p.compiles,approved p))

example : boolean (.object 3) = true := by kernel_rfl
example : Predicate.safe.answer (.object 3) = false := by kernel_rfl
example : Predicate.nan.answer (.primitive (.number .nan)) = true := by kernel_rfl
example : Predicate.nan.answer (.symbol 0) = false := by kernel_rfl
example : (Arg.make .function).compiles = true := by kernel_rfl
example : (Arg.script code).valid .hoist = false := by kernel_rfl
example : Arg.x.valid (post true) = false := by kernel_rfl
example : Arg.x.valid (post false) = true := by kernel_rfl
example : run false false (initial .empty) [⟨.boolean,.make .function,.flag true⟩] = none :=
  dynamic_disabled (p:=⟨.empty,[⟨.boolean,.make .function,.flag true⟩]⟩) rfl false
example : run false true (initial .empty) [⟨.boolean,.script code,.flag false⟩] = none :=
  dynamic_disabled (p:=⟨.empty,[⟨.boolean,.script code,.flag false⟩]⟩) rfl true
example : inspect "assert.sameValue(Boolean(function(){}()),false); assert.sameValue(typeof Boolean(x),\"boolean\"); var x;" = some (false,true) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(eval('var x')),false,\"eval\");assert.sameValue(Boolean(),false);" = some (true,true) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(new Date()),true);assert.sameValue(Boolean(new Number(Number.POSITIVE_INFINITY)),true);assert.sameValue(Boolean(new Function()),true);" = some (true,true) := by kernel_rfl
example : inspect "var sym=Symbol();assert.sameValue(Boolean(sym).valueOf(),true);" = some (false,true) := by kernel_rfl
example : inspect "assert.sameValue(Number.isInteger(Symbol('one')),false);assert.sameValue(Number.isFinite(new Number(13)),false);" = some (false,true) := by kernel_rfl
example : inspect "assert.sameValue(Number.isNaN([NaN]),false);assert.sameValue(Number.isNaN(NaN),true);assert.sameValue(Number.isSafeInteger(42),true);" = some (false,true) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(new Boolean(false)),true);assert.sameValue(Boolean(-0),false);" = some (false,true) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(function(){}()),false); assert.sameValue(typeof Boolean(x),\"boolean\"); " = some (false,false) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(function(){}),false); assert.sameValue(typeof Boolean(x),\"boolean\"); var x;" = none := by kernel_rfl
example : inspect "assert.sameValue(Boolean(eval('var y')),false,\"eval\");assert.sameValue(Boolean(),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(Boolean(eval('var x;evil()')),false,\"eval\");assert.sameValue(Boolean(),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(Boolean(eval('var x')),false,\"eval\");assert.sameValue(Boolean(),false); assert.sameValue(Boolean(x),false);" = some (true,false) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(new Date()),true);assert.sameValue(Boolean(new Number(Number.POSITIVE_INFINITY)),true);assert.sameValue(Boolean(new Function('return true;')),true);" = none := by kernel_rfl
example : inspect "assert.sameValue(Boolean(sym).valueOf(),true);" = some (false,false) := by kernel_rfl
example : inspect "assert.sameValue(Number.isIntegerX(Symbol('one')),false);assert.sameValue(Number.isFinite(new Number(13)),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(Number.isInteger(Symbol('one')),true);assert.sameValue(Number.isFinite(new Number(13)),false);" = some (false,false) := by kernel_rfl
example : inspect "assert.sameValue(Number.isNaN(NaN),false);assert.sameValue(Number.isNaN(NaN),true);assert.sameValue(Number.isSafeInteger(42),true);" = some (false,false) := by kernel_rfl
example : inspect "assert.sameValue(Boolean(Boolean(false)),true);assert.sameValue(Boolean(-0),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(Boolean(new Boolean(false)),true);assert.sameValue(Boolean(-0),false); x();" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl


end JsProof.Test262.ScalarArgument.Tests

#print axioms JsProof.Test262.ScalarArgument.V
#print axioms JsProof.Test262.ScalarArgument.Predicate
#print axioms JsProof.Test262.ScalarArgument.Predicate.key
#print axioms JsProof.Test262.ScalarArgument.Predicate.listed
#print axioms JsProof.Test262.ScalarArgument.Predicate.primitive
#print axioms JsProof.Test262.ScalarArgument.Predicate.answer
#print axioms JsProof.Test262.ScalarArgument.NonNumber
#print axioms JsProof.Test262.ScalarArgument.Predicate.negative
#print axioms JsProof.Test262.ScalarArgument.boolean
#print axioms JsProof.Test262.ScalarArgument.boxed
#print axioms JsProof.Test262.ScalarArgument.symbol
#print axioms JsProof.Test262.ScalarArgument.primitive
#print axioms JsProof.Test262.ScalarArgument.Call
#print axioms JsProof.Test262.ScalarArgument.booleanName
#print axioms JsProof.Test262.ScalarArgument.serve
#print axioms JsProof.Test262.ScalarArgument.Returned
#print axioms JsProof.Test262.ScalarArgument.invoked
#print axioms JsProof.Test262.ScalarArgument.returned
#print axioms JsProof.Test262.ScalarArgument.returned_iff
#print axioms JsProof.Test262.ScalarArgument.Returned.unique
#print axioms JsProof.Test262.ScalarArgument.Shape
#print axioms JsProof.Test262.ScalarArgument.scalarSlot
#print axioms JsProof.Test262.ScalarArgument.fits
#print axioms JsProof.Test262.ScalarArgument.filled
#print axioms JsProof.Test262.ScalarArgument.entry
#print axioms JsProof.Test262.ScalarArgument.singleton
#print axioms JsProof.Test262.ScalarArgument.Made
#print axioms JsProof.Test262.ScalarArgument.made
#print axioms JsProof.Test262.ScalarArgument.object_result
#print axioms JsProof.Test262.ScalarArgument.Setup
#print axioms JsProof.Test262.ScalarArgument.Scope
#print axioms JsProof.Test262.ScalarArgument.Setup.scope
#print axioms JsProof.Test262.ScalarArgument.xkey
#print axioms JsProof.Test262.ScalarArgument.skey
#print axioms JsProof.Test262.ScalarArgument.sym
#print axioms JsProof.Test262.ScalarArgument.plain
#print axioms JsProof.Test262.ScalarArgument.declare
#print axioms JsProof.Test262.ScalarArgument.env
#print axioms JsProof.Test262.ScalarArgument.memory
#print axioms JsProof.Test262.ScalarArgument.global_node
#print axioms JsProof.Test262.ScalarArgument.hoist
#print axioms JsProof.Test262.ScalarArgument.symbol_binding
#print axioms JsProof.Test262.ScalarArgument.code
#print axioms JsProof.Test262.ScalarArgument.post
#print axioms JsProof.Test262.ScalarArgument.direct_x
#print axioms JsProof.Test262.ScalarArgument.modes
#print axioms JsProof.Test262.ScalarArgument.Read
#print axioms JsProof.Test262.ScalarArgument.undef
#print axioms JsProof.Test262.ScalarArgument.read_symbol
#print axioms JsProof.Test262.ScalarArgument.read_x
#print axioms JsProof.Test262.ScalarArgument.bareThis
#print axioms JsProof.Test262.ScalarArgument.Iife
#print axioms JsProof.Test262.ScalarArgument.immediate
#print axioms JsProof.Test262.ScalarArgument.State
#print axioms JsProof.Test262.ScalarArgument.initial
#print axioms JsProof.Test262.ScalarArgument.State.advance
#print axioms JsProof.Test262.ScalarArgument.State.obj
#print axioms JsProof.Test262.ScalarArgument.State.atom
#print axioms JsProof.Test262.ScalarArgument.pristine
#print axioms JsProof.Test262.ScalarArgument.Arg
#print axioms JsProof.Test262.ScalarArgument.Arg.compiles
#print axioms JsProof.Test262.ScalarArgument.Arg.valid
#print axioms JsProof.Test262.ScalarArgument.Arg.result
#print axioms JsProof.Test262.ScalarArgument.Step
#print axioms JsProof.Test262.ScalarArgument.step
#print axioms JsProof.Test262.ScalarArgument.step_iff
#print axioms JsProof.Test262.ScalarArgument.Step.unique
#print axioms JsProof.Test262.ScalarArgument.Step.grows
#print axioms JsProof.Test262.ScalarArgument.Check
#print axioms JsProof.Test262.ScalarArgument.Program
#print axioms JsProof.Test262.ScalarArgument.granted
#print axioms JsProof.Test262.ScalarArgument.execute
#print axioms JsProof.Test262.ScalarArgument.Observed
#print axioms JsProof.Test262.ScalarArgument.execute_iff
#print axioms JsProof.Test262.ScalarArgument.run
#print axioms JsProof.Test262.ScalarArgument.Trace
#print axioms JsProof.Test262.ScalarArgument.run_iff
#print axioms JsProof.Test262.ScalarArgument.Trace.deterministic
#print axioms JsProof.Test262.ScalarArgument.Trace.grows
#print axioms JsProof.Test262.ScalarArgument.Program.compiles
#print axioms JsProof.Test262.ScalarArgument.Trace.requires
#print axioms JsProof.Test262.ScalarArgument.dynamic_disabled
#print axioms JsProof.Test262.ScalarArgument.approved
#print axioms JsProof.Test262.ScalarArgument.Runs
#print axioms JsProof.Test262.ScalarArgument.approved_iff
#print axioms JsProof.Test262.ScalarArgument.lex
#print axioms JsProof.Test262.ScalarArgument.Reader
#print axioms JsProof.Test262.ScalarArgument.predicate
#print axioms JsProof.Test262.ScalarArgument.predicate_key
#print axioms JsProof.Test262.ScalarArgument.number
#print axioms JsProof.Test262.ScalarArgument.bool
#print axioms JsProof.Test262.ScalarArgument.literal
#print axioms JsProof.Test262.ScalarArgument.textArg
#print axioms JsProof.Test262.ScalarArgument.fresh
#print axioms JsProof.Test262.ScalarArgument.argument
#print axioms JsProof.Test262.ScalarArgument.call
#print axioms JsProof.Test262.ScalarArgument.check
#print axioms JsProof.Test262.ScalarArgument.rest
#print axioms JsProof.Test262.ScalarArgument.parse
#print axioms JsProof.Test262.ScalarArgument.Installed
#print axioms JsProof.Test262.ScalarArgument.installed
#print axioms JsProof.Test262.ScalarArgument.Trace.permitted
#print axioms JsProof.Test262.ScalarArgument.Pass
#print axioms JsProof.Test262.ScalarArgument.verified
#print axioms JsProof.Test262.ScalarArgument.Pass.replay
#print axioms JsProof.Test262.ScalarArgument.Pass.execution
#print axioms JsProof.Test262.ScalarArgument.Predicate.exact
#print axioms JsProof.Test262.ScalarArgument.Predicate.exact_iff
#print axioms JsProof.Test262.ScalarArgument.Step.frame
#print axioms JsProof.Test262.ScalarArgument.Trace.frame
