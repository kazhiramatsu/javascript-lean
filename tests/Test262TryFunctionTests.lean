import Test262TryFunction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryFunction.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def fixture (attempt rescue cleanup expected : String) :=
  "var c1=0;function myFunction1(){try{" ++ attempt ++
  "}catch(err){" ++ rescue ++ "}finally{c1=1;" ++ cleanup ++ "}return 42;}" ++
  "var x1=myFunction1();if(x1!==" ++ expected ++ ")throw new Test262Error('result'+x1);" ++
  "if(c1!==1)throw new Test262Error('counter');"

theorem reference : accepted (fixture "return someValue;" "return 2;" "" "2") = true :=
  by kernel_rfl

theorem masked : accepted (fixture "throw new Test262Error('stop');" "return 2;" "return 3;" "3") =
    false := by kernel_rfl

theorem override : accepted (fixture "return 1;" "" "return 2;" "2") = true := by kernel_rfl
theorem fallback : accepted (fixture "" "" "" "42") = true := by kernel_rfl
theorem unboundEscape : accepted (fixture "return 2;" "" "return someValue;" "2") =
    false := by kernel_rfl

def outer (operand : String) :=
  "function myFunction1(){try{throw 'a';return 1;}catch(err){" ++ operand ++
  "\nreturn 4;}return 3;}try{var x1=myFunction1();throw new Test262Error('no throw');}" ++
  "catch(e){if(e!=='b'){throw new Test262Error('wrong '+e);}}"

theorem asi : accepted (outer "throw 'b'") = true := by kernel_rfl
theorem brokenThrow : accepted (outer "throw\n'b'") = false := by kernel_rfl
theorem nestedReturn : accepted (outer "return 4;") = false := by kernel_rfl
theorem shadow : accepted (outer "var someValue=4;") = false := by kernel_rfl
theorem trailing : accepted (outer "throw 'b';" ++ "x1=2;") = false := by kernel_rfl

end JsProof.Test262.TryFunction.Tests

#print axioms JsProof.Test262.TryFunction.Instruction
#print axioms JsProof.Test262.TryFunction.Instruction.run
#print axioms JsProof.Test262.TryFunction.block
#print axioms JsProof.Test262.TryFunction.Instruction.safe
#print axioms JsProof.Test262.TryFunction.block_safe
#print axioms JsProof.Test262.TryFunction.no_fallthrough
#print axioms JsProof.Test262.TryFunction.missing_aborts
#print axioms JsProof.Test262.TryFunction.Body
#print axioms JsProof.Test262.TryFunction.Body.clause
#print axioms JsProof.Test262.TryFunction.Body.handler
#print axioms JsProof.Test262.TryFunction.Body.finish
#print axioms JsProof.Test262.TryFunction.enter
#print axioms JsProof.Test262.TryFunction.Body.invoke
#print axioms JsProof.Test262.TryFunction.Body.Called
#print axioms JsProof.Test262.TryFunction.invoke_iff
#print axioms JsProof.Test262.TryFunction.Body.Called.preserve
#print axioms JsProof.Test262.TryFunction.install
#print axioms JsProof.Test262.TryFunction.assigned
#print axioms JsProof.Test262.TryFunction.unassigned
#print axioms JsProof.Test262.TryFunction.post_failed
#print axioms JsProof.Test262.TryFunction.Answer
#print axioms JsProof.Test262.TryFunction.assignment
#print axioms JsProof.Test262.TryFunction.assignment_safe
#print axioms JsProof.Test262.TryFunction.Caller
#print axioms JsProof.Test262.TryFunction.Caller.matchesResult
#print axioms JsProof.Test262.TryFunction.Caller.attempt
#print axioms JsProof.Test262.TryFunction.Caller.continueWith
#print axioms JsProof.Test262.TryFunction.Caller.observe
#print axioms JsProof.Test262.TryFunction.thrown_skips
#print axioms JsProof.Test262.TryFunction.caught_iff
#print axioms JsProof.Test262.TryFunction.caller_safe
#print axioms JsProof.Test262.TryFunction.Row
#print axioms JsProof.Test262.TryFunction.Row.pre
#print axioms JsProof.Test262.TryFunction.pre_failed
#print axioms JsProof.Test262.TryFunction.Row.run
#print axioms JsProof.Test262.TryFunction.Row.Proved
#print axioms JsProof.Test262.TryFunction.row_iff
#print axioms JsProof.Test262.TryFunction.Row.Proved.preserve
#print axioms JsProof.Test262.TryFunction.Runs
#print axioms JsProof.Test262.TryFunction.rows
#print axioms JsProof.Test262.TryFunction.rows_iff
#print axioms JsProof.Test262.TryFunction.Runs.preserve
#print axioms JsProof.Test262.TryFunction.Runs.every_call
#print axioms JsProof.Test262.TryFunction.Program
#print axioms JsProof.Test262.TryFunction.check
#print axioms JsProof.Test262.TryFunction.Observed
#print axioms JsProof.Test262.TryFunction.check_iff
#print axioms JsProof.Test262.TryFunction.lex
#print axioms JsProof.Test262.TryFunction.cname
#print axioms JsProof.Test262.TryFunction.xname
#print axioms JsProof.Test262.TryFunction.fnName
#print axioms JsProof.Test262.TryFunction.write
#print axioms JsProof.Test262.TryFunction.instruction
#print axioms JsProof.Test262.TryFunction.instructions
#print axioms JsProof.Test262.TryFunction.definition
#print axioms JsProof.Test262.TryFunction.empty
#print axioms JsProof.Test262.TryFunction.reference
#print axioms JsProof.Test262.TryFunction.guardError
#print axioms JsProof.Test262.TryFunction.guards
#print axioms JsProof.Test262.TryFunction.initialization
#print axioms JsProof.Test262.TryFunction.outer
#print axioms JsProof.Test262.TryFunction.caller
#print axioms JsProof.Test262.TryFunction.row
#print axioms JsProof.Test262.TryFunction.more
#print axioms JsProof.Test262.TryFunction.parse
#print axioms JsProof.Test262.TryFunction.Pass
#print axioms JsProof.Test262.TryFunction.pass_both
#print axioms JsProof.Test262.TryFunction.replay
#print axioms JsProof.Test262.TryFunction.Tests.reference
#print axioms JsProof.Test262.TryFunction.Tests.masked
#print axioms JsProof.Test262.TryFunction.Tests.override
#print axioms JsProof.Test262.TryFunction.Tests.fallback
#print axioms JsProof.Test262.TryFunction.Tests.unboundEscape
#print axioms JsProof.Test262.TryFunction.Tests.asi
#print axioms JsProof.Test262.TryFunction.Tests.brokenThrow
#print axioms JsProof.Test262.TryFunction.Tests.nestedReturn
#print axioms JsProof.Test262.TryFunction.Tests.shadow
#print axioms JsProof.Test262.TryFunction.Tests.trailing
