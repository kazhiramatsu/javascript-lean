import Test262BlockAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BlockAbrupt.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def attempt (body target : String) :=
  "try{" ++ body ++ "throw new Test262Error('skip');}" ++
  "catch(e){if(e!==" ++ target ++ "){throw new Test262Error('bad'+e);}}"

theorem nested_exit : accepted (attempt "{{throw 7;}throw 9;}throw 8;" "7") = true := by kernel_rfl
theorem skipped : accepted (attempt "throw 2;{throw 9;}" "9") = false := by kernel_rfl
def prefixSource := "assert.throws(ReferenceError,function(){{x();}});"
theorem unresolved_callee :
    accepted (prefixSource ++ attempt "throw 's';" "'s'") = true := by kernel_rfl
theorem trailing : accepted (attempt "throw 2;" "2" ++ "f();") = false := by kernel_rfl
theorem multiple : accepted (attempt "throw 2;" "2" ++ attempt "throw 7;" "7") = true := by kernel_rfl
theorem restricted : accepted (attempt "throw 2;throw/*\n*/3;" "2") = false := by kernel_rfl
theorem mismatched : accepted (attempt "throw 1;" "'1'") = false := by kernel_rfl
theorem incomplete : accepted (attempt "throw 7;{throw 1;" "7") = false := by kernel_rfl

theorem exact_path :
    (Body.more (.block (.literal (.num 6))) (.literal (.num 8))).path [] =
      [.closeBlock,.raised (.num 6),.openBlock] := by kernel_rfl

end JsProof.Test262.BlockAbrupt.Tests

#print axioms JsProof.Test262.BlockAbrupt.fill
#print axioms JsProof.Test262.BlockAbrupt.follow
#print axioms JsProof.Test262.BlockAbrupt.Followed
#print axioms JsProof.Test262.BlockAbrupt.follow_iff
#print axioms JsProof.Test262.BlockAbrupt.unchanged
#print axioms JsProof.Test262.BlockAbrupt.threw
#print axioms JsProof.Test262.BlockAbrupt.returned
#print axioms JsProof.Test262.BlockAbrupt.empty_fills
#print axioms JsProof.Test262.BlockAbrupt.present_wins
#print axioms JsProof.Test262.BlockAbrupt.Entry
#print axioms JsProof.Test262.BlockAbrupt.Log
#print axioms JsProof.Test262.BlockAbrupt.Act
#print axioms JsProof.Test262.BlockAbrupt.Body
#print axioms JsProof.Test262.BlockAbrupt.Body.first
#print axioms JsProof.Test262.BlockAbrupt.Body.path
#print axioms JsProof.Test262.BlockAbrupt.nested
#print axioms JsProof.Test262.BlockAbrupt.Body.eval
#print axioms JsProof.Test262.BlockAbrupt.first_only
#print axioms JsProof.Test262.BlockAbrupt.arbitrary_suffix
#print axioms JsProof.Test262.BlockAbrupt.diagnostics
#print axioms JsProof.Test262.BlockAbrupt.notEqual
#print axioms JsProof.Test262.BlockAbrupt.handler
#print axioms JsProof.Test262.BlockAbrupt.seen
#print axioms JsProof.Test262.BlockAbrupt.agrees
#print axioms JsProof.Test262.BlockAbrupt.statement
#print axioms JsProof.Test262.BlockAbrupt.agrees_true
#print axioms JsProof.Test262.BlockAbrupt.agrees_false
#print axioms JsProof.Test262.BlockAbrupt.caught_iff
#print axioms JsProof.Test262.BlockAbrupt.Test
#print axioms JsProof.Test262.BlockAbrupt.Test.step
#print axioms JsProof.Test262.BlockAbrupt.Test.ok
#print axioms JsProof.Test262.BlockAbrupt.chain
#print axioms JsProof.Test262.BlockAbrupt.history
#print axioms JsProof.Test262.BlockAbrupt.value
#print axioms JsProof.Test262.BlockAbrupt.verified
#print axioms JsProof.Test262.BlockAbrupt.completed
#print axioms JsProof.Test262.BlockAbrupt.interrupted
#print axioms JsProof.Test262.BlockAbrupt.chain_iff
#print axioms JsProof.Test262.BlockAbrupt.reference
#print axioms JsProof.Test262.BlockAbrupt.unresolved
#print axioms JsProof.Test262.BlockAbrupt.Program
#print axioms JsProof.Test262.BlockAbrupt.Program.tests
#print axioms JsProof.Test262.BlockAbrupt.initial
#print axioms JsProof.Test262.BlockAbrupt.check
#print axioms JsProof.Test262.BlockAbrupt.Observed
#print axioms JsProof.Test262.BlockAbrupt.check_iff
#print axioms JsProof.Test262.BlockAbrupt.lex
#print axioms JsProof.Test262.BlockAbrupt.probe
#print axioms JsProof.Test262.BlockAbrupt.diagnostic
#print axioms JsProof.Test262.BlockAbrupt.readBody
#print axioms JsProof.Test262.BlockAbrupt.readTest
#print axioms JsProof.Test262.BlockAbrupt.readMore
#print axioms JsProof.Test262.BlockAbrupt.parse
#print axioms JsProof.Test262.BlockAbrupt.Pass
#print axioms JsProof.Test262.BlockAbrupt.pass_both
#print axioms JsProof.Test262.BlockAbrupt.replay
#print axioms JsProof.Test262.BlockAbrupt.Tests.nested_exit
#print axioms JsProof.Test262.BlockAbrupt.Tests.skipped
#print axioms JsProof.Test262.BlockAbrupt.Tests.unresolved_callee
#print axioms JsProof.Test262.BlockAbrupt.Tests.trailing
#print axioms JsProof.Test262.BlockAbrupt.Tests.multiple
#print axioms JsProof.Test262.BlockAbrupt.Tests.restricted
#print axioms JsProof.Test262.BlockAbrupt.Tests.mismatched
#print axioms JsProof.Test262.BlockAbrupt.Tests.incomplete
#print axioms JsProof.Test262.BlockAbrupt.Tests.exact_path
