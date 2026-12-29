import Test262EqualityThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EqualityThrow.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def code (op repeated inner diagnostic : String) :=
  "var x=function(){throw 7;};var y=function(){throw 9;};try{x()" ++ op ++
    "y();throw new Test262Error('bad'+(x()" ++ repeated ++
    "y()));}catch(e){if(e===9){throw new Test262Error('wrong');}else{if(e!==" ++
    inner ++ "){throw new Test262Error('bad'+(" ++ diagnostic ++ "));}}}"

theorem integer : test (code "===" "===" "7" "e") = true := by kernel_rfl
theorem opposite : test (code "!==" "!==" "7" "e") = true := by kernel_rfl
theorem right_thrown : test (code "!==" "!==" "9" "e") = false := by kernel_rfl
theorem different_expr : test (code "===" "!==" "7" "e") = false := by kernel_rfl
theorem hidden_call : test (code "!==" "!==" "7" "f()") = false := by kernel_rfl
theorem loose : test (code "==" "==" "7" "e") = false := by kernel_rfl
theorem same_type : test "try{throw 'a';}catch(e){if(!(e==='a')){throw new Test262Error('bad');}}" = true := by kernel_rfl
theorem cross_type : test "try{throw '3';} catch(e){if(3===e){throw new Test262Error('bad');}}" = true := by kernel_rfl
theorem wrong_type : test "try{throw 3;} catch(e){if(e!=='3'){throw new Test262Error('bad');}}" = false := by kernel_rfl
theorem throw_break : test "try{throw/*\n*/3;}catch(e){if(e!==3){throw new Test262Error('bad');}}" = false := by kernel_rfl
theorem out_of_scope : test (code "===" "===" "7" "e" ++ "e;") = false := by kernel_rfl
theorem empty : test "" = false := by kernel_rfl


end JsProof.Test262.EqualityThrow.Tests

#print axioms JsProof.Test262.EqualityThrow.body
#print axioms JsProof.Test262.EqualityThrow.declare
#print axioms JsProof.Test262.EqualityThrow.setup
#print axioms JsProof.Test262.EqualityThrow.first
#print axioms JsProof.Test262.EqualityThrow.second
#print axioms JsProof.Test262.EqualityThrow.installed
#print axioms JsProof.Test262.EqualityThrow.called
#print axioms JsProof.Test262.EqualityThrow.stop_left
#print axioms JsProof.Test262.EqualityThrow.stop_right
#print axioms JsProof.Test262.EqualityThrow.pair
#print axioms JsProof.Test262.EqualityThrow.left_only
#print axioms JsProof.Test262.EqualityThrow.trace
#print axioms JsProof.Test262.EqualityThrow.Source
#print axioms JsProof.Test262.EqualityThrow.action
#print axioms JsProof.Test262.EqualityThrow.pair_threw
#print axioms JsProof.Test262.EqualityThrow.no_normal
#print axioms JsProof.Test262.EqualityThrow.Input
#print axioms JsProof.Test262.EqualityThrow.Input.read
#print axioms JsProof.Test262.EqualityThrow.Guard
#print axioms JsProof.Test262.EqualityThrow.Guard.holds
#print axioms JsProof.Test262.EqualityThrow.Guard.Evaluated
#print axioms JsProof.Test262.EqualityThrow.guard_iff
#print axioms JsProof.Test262.EqualityThrow.Block
#print axioms JsProof.Test262.EqualityThrow.Block.passes
#print axioms JsProof.Test262.EqualityThrow.handler
#print axioms JsProof.Test262.EqualityThrow.Completes
#print axioms JsProof.Test262.EqualityThrow.caught
#print axioms JsProof.Test262.EqualityThrow.both_guards
#print axioms JsProof.Test262.EqualityThrow.caught_left
#print axioms JsProof.Test262.EqualityThrow.tried
#print axioms JsProof.Test262.EqualityThrow.tried_iff
#print axioms JsProof.Test262.EqualityThrow.drive
#print axioms JsProof.Test262.EqualityThrow.Blocks
#print axioms JsProof.Test262.EqualityThrow.drive_iff
#print axioms JsProof.Test262.EqualityThrow.Program
#print axioms JsProof.Test262.EqualityThrow.literal
#print axioms JsProof.Test262.EqualityThrow.run
#print axioms JsProof.Test262.EqualityThrow.Runs
#print axioms JsProof.Test262.EqualityThrow.run_iff
#print axioms JsProof.Test262.EqualityThrow.literals_restore
#print axioms JsProof.Test262.EqualityThrow.Tokens
#print axioms JsProof.Test262.EqualityThrow.lex
#print axioms JsProof.Test262.EqualityThrow.Read.op
#print axioms JsProof.Test262.EqualityThrow.Read.literal
#print axioms JsProof.Test262.EqualityThrow.Read.input
#print axioms JsProof.Test262.EqualityThrow.Read.inverted
#print axioms JsProof.Test262.EqualityThrow.Read.guardTest
#print axioms JsProof.Test262.EqualityThrow.Read.invoke
#print axioms JsProof.Test262.EqualityThrow.Read.Extra
#print axioms JsProof.Test262.EqualityThrow.Read.diagnostic
#print axioms JsProof.Test262.EqualityThrow.Read.declaration
#print axioms JsProof.Test262.EqualityThrow.Read.catchHead
#print axioms JsProof.Test262.EqualityThrow.Read.tryHead
#print axioms JsProof.Test262.EqualityThrow.Read.calls
#print axioms JsProof.Test262.EqualityThrow.Read.block
#print axioms JsProof.Test262.EqualityThrow.Read.literals
#print axioms JsProof.Test262.EqualityThrow.parse
#print axioms JsProof.Test262.EqualityThrow.succeeds
#print axioms JsProof.Test262.EqualityThrow.check
#print axioms JsProof.Test262.EqualityThrow.Effects
#print axioms JsProof.Test262.EqualityThrow.succeeds_iff
#print axioms JsProof.Test262.EqualityThrow.check_iff
#print axioms JsProof.Test262.EqualityThrow.Pass
#print axioms JsProof.Test262.EqualityThrow.pass_both
#print axioms JsProof.Test262.EqualityThrow.replay
#print axioms JsProof.Test262.EqualityThrow.Tests.integer
#print axioms JsProof.Test262.EqualityThrow.Tests.opposite
#print axioms JsProof.Test262.EqualityThrow.Tests.right_thrown
#print axioms JsProof.Test262.EqualityThrow.Tests.different_expr
#print axioms JsProof.Test262.EqualityThrow.Tests.hidden_call
#print axioms JsProof.Test262.EqualityThrow.Tests.loose
#print axioms JsProof.Test262.EqualityThrow.Tests.same_type
#print axioms JsProof.Test262.EqualityThrow.Tests.cross_type
#print axioms JsProof.Test262.EqualityThrow.Tests.wrong_type
#print axioms JsProof.Test262.EqualityThrow.Tests.throw_break
#print axioms JsProof.Test262.EqualityThrow.Tests.out_of_scope
#print axioms JsProof.Test262.EqualityThrow.Tests.empty
