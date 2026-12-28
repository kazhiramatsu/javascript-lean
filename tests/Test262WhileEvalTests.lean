import Test262WhileEval
import Test262Reflexivity

set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WhileEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def probe (name expected : String) :=
  "if(" ++ name ++ "!==" ++ expected ++ "){throw new Test262Error('guard');}"

def directCode (expr : String) :=
  "var __evaluated;var __condition=3\n__evaluated=eval(\"while(__condition<6)eval(\\\"" ++
  expr ++ "\\\");\");" ++ probe "__condition" "6" ++ probe "__evaluated" "5"

def splitCode (separator expected : String) :=
  "var __evaluated;var __condition=2,__odds=7;__evaluated=eval(\"do{__condition++;" ++
  "if(((''+__condition/2).split('" ++ separator ++ "')).length>1)continue;__odds++;}" ++
  "while(__condition<4)\");" ++ probe "__odds" "8" ++ probe "__evaluated" expected

theorem incremented : accepted (directCode "__condition++") = true := by kernel_rfl

theorem split : accepted (splitCode "." "7") = true := by kernel_rfl

theorem innerExtra : accepted (directCode "__condition++;__condition++") = false := by kernel_rfl

theorem restricted : accepted (directCode "__condition\\\\n++") = false := by kernel_rfl

theorem wrongOperand : accepted (directCode "__odds++") = false := by kernel_rfl

theorem changedSeparator : accepted (splitCode "," "7") = false := by kernel_rfl

theorem previous : accepted (splitCode "." "8") = false := by kernel_rfl

def terminal (expr value : String) :=
  "var __evaluated,__in__do;__evaluated=eval(\"" ++ expr ++ "\");" ++
  probe "__in__do" "3" ++ probe "__evaluated" value

theorem post : accepted (terminal "do __in__do=3;while(null)" "3") = true := by kernel_rfl

theorem hiddenTail : accepted (terminal "do __in__do=3;while(null);3" "3") = false := by kernel_rfl

theorem changedValue : accepted (terminal "do __in__do=3;while(null)" "undefined") = false := by
  kernel_rfl

theorem oddLast :
    checkCount ⟨.split,.pre,6,3,7,.num 3,.undef⟩ = true := by kernel_rfl

theorem failedTermination :
    checkCount ⟨.split,.post,9,3,7,.num 3,.undef⟩ = false := by kernel_rfl

end JsProof.Test262.WhileEval.Tests

#print axioms JsProof.Test262.WhileEval.dot
#print axioms JsProof.Test262.WhileEval.Half
#print axioms JsProof.Test262.WhileEval.Half.skip
#print axioms JsProof.Test262.WhileEval.assemble
#print axioms JsProof.Test262.WhileEval.assemble_iff
#print axioms JsProof.Test262.WhileEval.tokens
#print axioms JsProof.Test262.WhileEval.observe
#print axioms JsProof.Test262.WhileEval.Computed
#print axioms JsProof.Test262.WhileEval.observe_iff
#print axioms JsProof.Test262.WhileEval.branch
#print axioms JsProof.Test262.WhileEval.Mode
#print axioms JsProof.Test262.WhileEval.Move
#print axioms JsProof.Test262.WhileEval.selected
#print axioms JsProof.Test262.WhileEval.Selected
#print axioms JsProof.Test262.WhileEval.selected_iff
#print axioms JsProof.Test262.WhileEval.plan
#print axioms JsProof.Test262.WhileEval.Plan
#print axioms JsProof.Test262.WhileEval.plan_iff
#print axioms JsProof.Test262.WhileEval.Plan.length
#print axioms JsProof.Test262.WhileEval.increments
#print axioms JsProof.Test262.WhileEval.State
#print axioms JsProof.Test262.WhileEval.Move.leave
#print axioms JsProof.Test262.WhileEval.Move.change
#print axioms JsProof.Test262.WhileEval.Move.proceeds
#print axioms JsProof.Test262.WhileEval.continue_empty
#print axioms JsProof.Test262.WhileEval.inner_postfix
#print axioms JsProof.Test262.WhileEval.Fallback
#print axioms JsProof.Test262.WhileEval.body
#print axioms JsProof.Test262.WhileEval.code
#print axioms JsProof.Test262.WhileEval.result
#print axioms JsProof.Test262.WhileEval.trace
#print axioms JsProof.Test262.WhileEval.tests
#print axioms JsProof.Test262.WhileEval.execution
#print axioms JsProof.Test262.WhileEval.final_state
#print axioms JsProof.Test262.WhileEval.equal
#print axioms JsProof.Test262.WhileEval.Count
#print axioms JsProof.Test262.WhileEval.Count.steps
#print axioms JsProof.Test262.WhileEval.allowed
#print axioms JsProof.Test262.WhileEval.Safe
#print axioms JsProof.Test262.WhileEval.allowed_iff
#print axioms JsProof.Test262.WhileEval.Count.field
#print axioms JsProof.Test262.WhileEval.matchCount
#print axioms JsProof.Test262.WhileEval.MatchedCount
#print axioms JsProof.Test262.WhileEval.matchCount_iff
#print axioms JsProof.Test262.WhileEval.checkCount
#print axioms JsProof.Test262.WhileEval.Counted
#print axioms JsProof.Test262.WhileEval.count_iff
#print axioms JsProof.Test262.WhileEval.Work
#print axioms JsProof.Test262.WhileEval.Simple
#print axioms JsProof.Test262.WhileEval.Work.body
#print axioms JsProof.Test262.WhileEval.Work.verify
#print axioms JsProof.Test262.WhileEval.Simple.code
#print axioms JsProof.Test262.WhileEval.matchSimple
#print axioms JsProof.Test262.WhileEval.MatchedSimple
#print axioms JsProof.Test262.WhileEval.matchSimple_iff
#print axioms JsProof.Test262.WhileEval.checkSimple
#print axioms JsProof.Test262.WhileEval.Finished
#print axioms JsProof.Test262.WhileEval.simple_iff
#print axioms JsProof.Test262.WhileEval.order_matters
#print axioms JsProof.Test262.WhileEval.Program
#print axioms JsProof.Test262.WhileEval.check
#print axioms JsProof.Test262.WhileEval.Observed
#print axioms JsProof.Test262.WhileEval.check_iff
#print axioms JsProof.Test262.WhileEval.lex
#print axioms JsProof.Test262.WhileEval.Scanned
#print axioms JsProof.Test262.WhileEval.scanned
#print axioms JsProof.Test262.WhileEval.Scanned.unique
#print axioms JsProof.Test262.WhileEval.decode
#print axioms JsProof.Test262.WhileEval.direct
#print axioms JsProof.Test262.WhileEval.complete
#print axioms JsProof.Test262.WhileEval.endScript
#print axioms JsProof.Test262.WhileEval.closed
#print axioms JsProof.Test262.WhileEval.increment
#print axioms JsProof.Test262.WhileEval.inner
#print axioms JsProof.Test262.WhileEval.inner_complete
#print axioms JsProof.Test262.WhileEval.evaluated
#print axioms JsProof.Test262.WhileEval.answer
#print axioms JsProof.Test262.WhileEval.plain
#print axioms JsProof.Test262.WhileEval.jump
#print axioms JsProof.Test262.WhileEval.less
#print axioms JsProof.Test262.WhileEval.splitting
#print axioms JsProof.Test262.WhileEval.field
#print axioms JsProof.Test262.WhileEval.count
#print axioms JsProof.Test262.WhileEval.parse
#print axioms JsProof.Test262.WhileEval.Pass
#print axioms JsProof.Test262.WhileEval.pass_both
#print axioms JsProof.Test262.WhileEval.replay
#print axioms JsProof.Test262.WhileEval.Tests.incremented
#print axioms JsProof.Test262.WhileEval.Tests.split
#print axioms JsProof.Test262.WhileEval.Tests.innerExtra
#print axioms JsProof.Test262.WhileEval.Tests.restricted
#print axioms JsProof.Test262.WhileEval.Tests.wrongOperand
#print axioms JsProof.Test262.WhileEval.Tests.changedSeparator
#print axioms JsProof.Test262.WhileEval.Tests.previous
#print axioms JsProof.Test262.WhileEval.Tests.post
#print axioms JsProof.Test262.WhileEval.Tests.hiddenTail
#print axioms JsProof.Test262.WhileEval.Tests.changedValue
#print axioms JsProof.Test262.WhileEval.Tests.oddLast
#print axioms JsProof.Test262.WhileEval.Tests.failedTermination
