import Test262TrySwitch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TrySwitch.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def sample (guardValue : String) (extra : String := "") : String :=
  "function SwitchTest1(value){var result=1;try{switch(value){" ++
  "default:result+=2;break;" ++ extra ++
  "case 8:result+=7;throw result;break;}return result;}" ++
  "catch(e){if((value===8)&&(e!==" ++ guardValue ++ "))throw new Test262Error('a'+e);" ++
  "if((value===7)&&(e!==9))throw new Test262Error('b'+e);}" ++
  "finally{return result;}}" ++
  "if(SwitchTest1(8)!==8)throw new Test262Error('x');" ++
  "if(SwitchTest1(9)!==3)throw new Test262Error('y');"

example : accepted (sample "8") = true := by kernel_rfl

-- The guard fails but finally still returns the expected 8.
example : accepted (sample "6") = false := by kernel_rfl

example : accepted (sample "8" "default:result+=4;break;") = false := by kernel_rfl
example : accepted (sample "8" "case 4:result+=4;throw\n4;") = false := by kernel_rfl
example : accepted (sample "8" ++ "SwitchTest1(4);") = false := by kernel_rfl
example : accepted (sample "8" ++ "var c2=0;") = false := by kernel_rfl

-- State increments for each selector and each executed body distinguish
-- matching after default from falling through after a prior match.
def caseProbe : CaseBlock.Selector Nat Nat Nat :=
  fun n s => if n = 0 then some (.error 12,s+1) else some (.ok (n == 1),s+1)

def step (k : Nat) : TryFlow.Action Nat Nat :=
  fun s => some (.normal (some k), s + k)

example : CaseBlock.run 0 caseProbe step [(some 2,20),(none,40),(some 1,80)] 0 =
    some (.normal (some 80),82) := by kernel_rfl
example : CaseBlock.run 0 caseProbe step [(some 2,20),(none,40),(some 3,80)] 0 =
    some (.normal (some 80),122) := by kernel_rfl
example : CaseBlock.run 0 caseProbe step [(some 1,20),(none,40),(some 0,80)] 0 =
    some (.normal (some 80),141) := by kernel_rfl
example : CaseBlock.run 0 caseProbe step [(some 2,20),(none,40),(some 0,80)] 0 =
    some (.thrown 12,2) := by kernel_rfl

end JsProof.Test262.TrySwitch.Tests

#print axioms JsProof.Test262.CaseBlock.Clause
#print axioms JsProof.Test262.CaseBlock.Selector
#print axioms JsProof.Test262.CaseBlock.Decision
#print axioms JsProof.Test262.CaseBlock.select
#print axioms JsProof.Test262.CaseBlock.Selected
#print axioms JsProof.Test262.CaseBlock.selected_iff
#print axioms JsProof.Test262.CaseBlock.Selected.unique
#print axioms JsProof.Test262.CaseBlock.Missed
#print axioms JsProof.Test262.CaseBlock.Missed.skip
#print axioms JsProof.Test262.CaseBlock.after_default
#print axioms JsProof.Test262.CaseBlock.default_on_miss
#print axioms JsProof.Test262.CaseBlock.fall
#print axioms JsProof.Test262.CaseBlock.Falls
#print axioms JsProof.Test262.CaseBlock.run
#print axioms JsProof.Test262.CaseBlock.Execution
#print axioms JsProof.Test262.CaseBlock.falls_iff
#print axioms JsProof.Test262.CaseBlock.run_iff
#print axioms JsProof.Test262.CaseBlock.Execution.unique
#print axioms JsProof.Test262.CaseBlock.no_later_selectors
#print axioms JsProof.Test262.CaseBlock.throw_first
#print axioms JsProof.Test262.CaseBlock.carry_empty
#print axioms JsProof.Test262.TrySwitch.V
#print axioms JsProof.Test262.TrySwitch.Clause
#print axioms JsProof.Test262.TrySwitch.result
#print axioms JsProof.Test262.TrySwitch.flag
#print axioms JsProof.Test262.TrySwitch.returned
#print axioms JsProof.Test262.TrySwitch.select
#print axioms JsProof.Test262.TrySwitch.dispatch
#print axioms JsProof.Test262.TrySwitch.selected
#print axioms JsProof.Test262.TrySwitch.safe_fall
#print axioms JsProof.Test262.TrySwitch.safe_switch
#print axioms JsProof.Test262.TrySwitch.give
#print axioms JsProof.Test262.TrySwitch.give_safe
#print axioms JsProof.Test262.TrySwitch.Guard
#print axioms JsProof.Test262.TrySwitch.Guard.stmt
#print axioms JsProof.Test262.TrySwitch.Function
#print axioms JsProof.Test262.TrySwitch.rescue
#print axioms JsProof.Test262.TrySwitch.Function.start
#print axioms JsProof.Test262.TrySwitch.Function.body
#print axioms JsProof.Test262.TrySwitch.monitored_body
#print axioms JsProof.Test262.TrySwitch.Function.invoke
#print axioms JsProof.Test262.TrySwitch.Called
#print axioms JsProof.Test262.TrySwitch.invoke_iff
#print axioms JsProof.Test262.TrySwitch.Called.safe
#print axioms JsProof.Test262.TrySwitch.outer
#print axioms JsProof.Test262.TrySwitch.Instruction
#print axioms JsProof.Test262.TrySwitch.Instruction.step
#print axioms JsProof.Test262.TrySwitch.Step
#print axioms JsProof.Test262.TrySwitch.step_iff
#print axioms JsProof.Test262.TrySwitch.Step.safe
#print axioms JsProof.Test262.TrySwitch.Program
#print axioms JsProof.Test262.TrySwitch.run
#print axioms JsProof.Test262.TrySwitch.Trace
#print axioms JsProof.Test262.TrySwitch.run_iff
#print axioms JsProof.Test262.TrySwitch.Trace.safe
#print axioms JsProof.Test262.TrySwitch.split_safe
#print axioms JsProof.Test262.TrySwitch.check
#print axioms JsProof.Test262.TrySwitch.Observed
#print axioms JsProof.Test262.TrySwitch.check_iff
#print axioms JsProof.Test262.TrySwitch.amount
#print axioms JsProof.Test262.TrySwitch.stop
#print axioms JsProof.Test262.TrySwitch.raised
#print axioms JsProof.Test262.TrySwitch.effect
#print axioms JsProof.Test262.TrySwitch.cleanup
#print axioms JsProof.Test262.TrySwitch.piece
#print axioms JsProof.Test262.TrySwitch.casesOf
#print axioms JsProof.Test262.TrySwitch.catchGuard
#print axioms JsProof.Test262.TrySwitch.giveResult
#print axioms JsProof.Test262.TrySwitch.function
#print axioms JsProof.Test262.TrySwitch.lex
#print axioms JsProof.Test262.TrySwitch.throwLiteral
#print axioms JsProof.Test262.TrySwitch.prelude
#print axioms JsProof.Test262.TrySwitch.failureMessage
#print axioms JsProof.Test262.TrySwitch.assertion
#print axioms JsProof.Test262.TrySwitch.flagTest
#print axioms JsProof.Test262.TrySwitch.wrapped
#print axioms JsProof.Test262.TrySwitch.extension
#print axioms JsProof.Test262.TrySwitch.parse
#print axioms JsProof.Test262.TrySwitch.Pass
#print axioms JsProof.Test262.TrySwitch.pass_both
#print axioms JsProof.Test262.TrySwitch.replay
