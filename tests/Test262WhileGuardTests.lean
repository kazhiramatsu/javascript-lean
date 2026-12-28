import Test262WhileGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WhileGuard.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def probe (n expected : String) :=
  "if(" ++ n ++ "!==" ++ expected ++ "){throw new Test262Error('guard');}"

def trial := "var __in__do;do __in__do=6;while(null);" ++ probe "__in__do" "6"

theorem assigned : accepted trial = true := by kernel_rfl

theorem skipped :
    accepted ("var __in__do;while(null)__in__do=6;" ++ probe "__in__do" "6") = false := by
  kernel_rfl

def callTrial (before : Bool) (v : String) : String :=
  let guard := "while(function __func(){return " ++ v ++ ";}())"
  let body := "{var __reached=7;break;}"
  (if before then guard ++ body else "do " ++ body ++ guard ++ ";") ++ probe "__reached" "7"

theorem early : accepted (callTrial false "false") = true := by kernel_rfl

theorem earlyPre : accepted (callTrial true "false") = false := by kernel_rfl

theorem returned : accepted (callTrial true "true") = true := by kernel_rfl

theorem empty : accepted "var __in__do;" = false := by kernel_rfl

theorem suffix : accepted (trial ++ "check=1;") = false := by kernel_rfl

theorem looping :
    accepted ("var __in__do;do __in__do=1;while(true);" ++ probe "__in__do" "1") = false := by
  kernel_rfl

theorem restricted :
    accepted (callTrial true "\n1") = false := by kernel_rfl

theorem changed :
    accepted ("while({}){var __in__do=2;if(check)break;}" ++ probe "__in__do" "2") = false := by
  kernel_rfl

end JsProof.Test262.WhileGuard.Tests

#print axioms JsProof.Test262.WhileLoop.Order
#print axioms JsProof.Test262.WhileLoop.Code
#print axioms JsProof.Test262.WhileLoop.Code.machine
#print axioms JsProof.Test262.WhileLoop.enter
#print axioms JsProof.Test262.WhileLoop.Begin
#print axioms JsProof.Test262.WhileLoop.begin_iff
#print axioms JsProof.Test262.WhileLoop.Execution
#print axioms JsProof.Test262.WhileLoop.run
#print axioms JsProof.Test262.WhileLoop.equivalent
#print axioms JsProof.Test262.WhileLoop.run_iff
#print axioms JsProof.Test262.WhileLoop.Execution.exact
#print axioms JsProof.Test262.WhileLoop.Execution.deterministic
#print axioms JsProof.Test262.WhileLoop.pre_test
#print axioms JsProof.Test262.WhileLoop.test_false
#print axioms JsProof.Test262.WhileLoop.test_throw
#print axioms JsProof.Test262.WhileLoop.post_exit
#print axioms JsProof.Test262.WhileLoop.post_test
#print axioms JsProof.Test262.WhileLoop.post_throw
#print axioms JsProof.Test262.WhileLoop.shift
#print axioms JsProof.Test262.WhileLoop.shifted
#print axioms JsProof.Test262.WhileLoop.no_exit
#print axioms JsProof.Test262.WhileGuard.Guard
#print axioms JsProof.Test262.WhileGuard.Work
#print axioms JsProof.Test262.WhileGuard.Event
#print axioms JsProof.Test262.WhileGuard.State
#print axioms JsProof.Test262.WhileGuard.report
#print axioms JsProof.Test262.WhileGuard.put
#print axioms JsProof.Test262.WhileGuard.Guard.read
#print axioms JsProof.Test262.WhileGuard.Guard.effects
#print axioms JsProof.Test262.WhileGuard.test
#print axioms JsProof.Test262.WhileGuard.visible
#print axioms JsProof.Test262.WhileGuard.private_name
#print axioms JsProof.Test262.WhileGuard.body
#print axioms JsProof.Test262.WhileGuard.code
#print axioms JsProof.Test262.WhileGuard.pre_false
#print axioms JsProof.Test262.WhileGuard.post_false
#print axioms JsProof.Test262.WhileGuard.skip_call
#print axioms JsProof.Test262.WhileGuard.called
#print axioms JsProof.Test262.WhileGuard.hidden
#print axioms JsProof.Test262.WhileGuard.Trial
#print axioms JsProof.Test262.WhileGuard.Trial.machine
#print axioms JsProof.Test262.WhileGuard.compare
#print axioms JsProof.Test262.WhileGuard.Scope
#print axioms JsProof.Test262.WhileGuard.scope
#print axioms JsProof.Test262.WhileGuard.trial
#print axioms JsProof.Test262.WhileGuard.Matched
#print axioms JsProof.Test262.WhileGuard.compare_iff
#print axioms JsProof.Test262.WhileGuard.trial_iff
#print axioms JsProof.Test262.WhileGuard.run
#print axioms JsProof.Test262.WhileGuard.Sequence
#print axioms JsProof.Test262.WhileGuard.sequence_iff
#print axioms JsProof.Test262.WhileGuard.Program
#print axioms JsProof.Test262.WhileGuard.Program.start
#print axioms JsProof.Test262.WhileGuard.check
#print axioms JsProof.Test262.WhileGuard.Observed
#print axioms JsProof.Test262.WhileGuard.check_iff
#print axioms JsProof.Test262.WhileGuard.lex
#print axioms JsProof.Test262.WhileGuard.verified
#print axioms JsProof.Test262.WhileGuard.readLoop
#print axioms JsProof.Test262.WhileGuard.plain
#print axioms JsProof.Test262.WhileGuard.trials
#print axioms JsProof.Test262.WhileGuard.simple
#print axioms JsProof.Test262.WhileGuard.named
#print axioms JsProof.Test262.WhileGuard.inspect
#print axioms JsProof.Test262.WhileGuard.objectLiteral
#print axioms JsProof.Test262.WhileGuard.returning
#print axioms JsProof.Test262.WhileGuard.declaring
#print axioms JsProof.Test262.WhileGuard.single
#print axioms JsProof.Test262.WhileGuard.hiddenName
#print axioms JsProof.Test262.WhileGuard.parse
#print axioms JsProof.Test262.WhileGuard.Pass
#print axioms JsProof.Test262.WhileGuard.pass_both
#print axioms JsProof.Test262.WhileGuard.replay
#print axioms JsProof.Test262.WhileGuard.Tests.assigned
#print axioms JsProof.Test262.WhileGuard.Tests.skipped
#print axioms JsProof.Test262.WhileGuard.Tests.early
#print axioms JsProof.Test262.WhileGuard.Tests.earlyPre
#print axioms JsProof.Test262.WhileGuard.Tests.returned
#print axioms JsProof.Test262.WhileGuard.Tests.empty
#print axioms JsProof.Test262.WhileGuard.Tests.suffix
#print axioms JsProof.Test262.WhileGuard.Tests.looping
#print axioms JsProof.Test262.WhileGuard.Tests.restricted
#print axioms JsProof.Test262.WhileGuard.Tests.changed
