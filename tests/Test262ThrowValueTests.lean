import Test262ThrowValue
import Test262Reflexivity

set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ThrowValue.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def guardCode (input expected : String) :=
  "try{throw " ++ input ++ ";}catch(e){if(e!==" ++ expected ++ ")throw new Test262Error('bad'+e);}"

def sameCode (input expected : String) :=
  "try{throw " ++ input ++ ";}catch(e){assert.sameValue(e," ++ expected ++ ");}"

theorem selected :
    accepted ("var a=true;var b=false;" ++ guardCode "((a&&(!b))?'yes':'no')" "'yes'" ++
      sameCode "-0" "-0") = true := by kernel_rfl

theorem numeric : accepted (guardCode "2.25-0.25" "2") = true := by kernel_rfl

theorem lazy : accepted (guardCode "true||b" "true") = true := by kernel_rfl

theorem missing : accepted (guardCode "false||b" "false") = false := by kernel_rfl

theorem minusZero : accepted (sameCode "-0" "0") = false := by kernel_rfl

theorem notANumber : accepted (guardCode "NaN" "NaN") = false := by kernel_rfl

theorem nanSame : accepted (sameCode "NaN" "NaN") = true := by kernel_rfl

theorem changed : accepted (guardCode "1<<3" "4") = false := by kernel_rfl

theorem missingCatch : accepted "var a=1;" = false := by kernel_rfl

theorem newlineThrow : accepted (guardCode "/*\n*/1" "1") = false := by kernel_rfl

theorem trailing : accepted (sameCode "1" "1" ++ "var b=2;") = false := by kernel_rfl

theorem ambiguous : accepted (guardCode "false" "true&&false") = false := by kernel_rfl

theorem shadow : accepted ("var NaN=1;" ++ sameCode "NaN" "1") = false := by kernel_rfl

end JsProof.Test262.ThrowValue.Tests

#print axioms JsProof.Test262.TryFlow.Result
#print axioms JsProof.Test262.TryFlow.Result.fill
#print axioms JsProof.Test262.TryFlow.Result.normalExit
#print axioms JsProof.Test262.TryFlow.Result.fault
#print axioms JsProof.Test262.TryFlow.Outcome
#print axioms JsProof.Test262.TryFlow.Action
#print axioms JsProof.Test262.TryFlow.Handler
#print axioms JsProof.Test262.TryFlow.handle
#print axioms JsProof.Test262.TryFlow.Handled
#print axioms JsProof.Test262.TryFlow.handled_iff
#print axioms JsProof.Test262.TryFlow.restore
#print axioms JsProof.Test262.TryFlow.clean
#print axioms JsProof.Test262.TryFlow.Cleaned
#print axioms JsProof.Test262.TryFlow.cleaned_iff
#print axioms JsProof.Test262.TryFlow.run
#print axioms JsProof.Test262.TryFlow.Execution
#print axioms JsProof.Test262.TryFlow.run_iff
#print axioms JsProof.Test262.TryFlow.Execution.deterministic
#print axioms JsProof.Test262.TryFlow.raise
#print axioms JsProof.Test262.TryFlow.value
#print axioms JsProof.Test262.TryFlow.empty
#print axioms JsProof.Test262.TryFlow.caught_iff
#print axioms JsProof.Test262.TryFlow.caught
#print axioms JsProof.Test262.TryFlow.bypass
#print axioms JsProof.Test262.TryFlow.thrown_undefined
#print axioms JsProof.Test262.TryFlow.normal_keeps
#print axioms JsProof.Test262.TryFlow.abrupt_replaces
#print axioms JsProof.Test262.TryFlow.rethrow
#print axioms JsProof.Test262.TryFlow.once
#print axioms JsProof.Test262.TryFlow.after_return
#print axioms JsProof.Test262.TryFlow.after_throw
#print axioms JsProof.Test262.TryFlow.unsupported
#print axioms JsProof.Test262.ThrowValue.Name
#print axioms JsProof.Test262.ThrowValue.Store
#print axioms JsProof.Test262.ThrowValue.Store.get
#print axioms JsProof.Test262.ThrowValue.Store.set
#print axioms JsProof.Test262.ThrowValue.Store.here
#print axioms JsProof.Test262.ThrowValue.Store.other
#print axioms JsProof.Test262.ThrowValue.Expr
#print axioms JsProof.Test262.ThrowValue.compute
#print axioms JsProof.Test262.ThrowValue.eval
#print axioms JsProof.Test262.ThrowValue.Evaluated
#print axioms JsProof.Test262.ThrowValue.evaluated
#print axioms JsProof.Test262.ThrowValue.Evaluated.known
#print axioms JsProof.Test262.ThrowValue.eval_iff
#print axioms JsProof.Test262.ThrowValue.Comparison
#print axioms JsProof.Test262.ThrowValue.Comparison.test
#print axioms JsProof.Test262.ThrowValue.Comparison.holds
#print axioms JsProof.Test262.ThrowValue.comparison_iff
#print axioms JsProof.Test262.ThrowValue.signed_zero
#print axioms JsProof.Test262.ThrowValue.nan
#print axioms JsProof.Test262.ThrowValue.Trial
#print axioms JsProof.Test262.ThrowValue.Payload
#print axioms JsProof.Test262.ThrowValue.undef
#print axioms JsProof.Test262.ThrowValue.Trial.after
#print axioms JsProof.Test262.ThrowValue.Trial.value
#print axioms JsProof.Test262.ThrowValue.Trial.handler
#print axioms JsProof.Test262.ThrowValue.Trial.final
#print axioms JsProof.Test262.ThrowValue.Trial.Ends
#print axioms JsProof.Test262.ThrowValue.final_iff
#print axioms JsProof.Test262.ThrowValue.Trial.accept
#print axioms JsProof.Test262.ThrowValue.Caught
#print axioms JsProof.Test262.ThrowValue.trial_iff
#print axioms JsProof.Test262.ThrowValue.unchanged
#print axioms JsProof.Test262.ThrowValue.Instruction
#print axioms JsProof.Test262.ThrowValue.Program
#print axioms JsProof.Test262.ThrowValue.step
#print axioms JsProof.Test262.ThrowValue.Step
#print axioms JsProof.Test262.ThrowValue.step_iff
#print axioms JsProof.Test262.ThrowValue.run
#print axioms JsProof.Test262.ThrowValue.Runs
#print axioms JsProof.Test262.ThrowValue.run_iff
#print axioms JsProof.Test262.ThrowValue.check
#print axioms JsProof.Test262.ThrowValue.Observed
#print axioms JsProof.Test262.ThrowValue.check_iff
#print axioms JsProof.Test262.ThrowValue.Runs.final_caught
#print axioms JsProof.Test262.ThrowValue.Runs.unique
#print axioms JsProof.Test262.ThrowValue.piece
#print axioms JsProof.Test262.ThrowValue.scan
#print axioms JsProof.Test262.ThrowValue.lex
#print axioms JsProof.Test262.ThrowValue.signed
#print axioms JsProof.Test262.ThrowValue.numeric
#print axioms JsProof.Test262.ThrowValue.fraction
#print axioms JsProof.Test262.ThrowValue.literal
#print axioms JsProof.Test262.ThrowValue.binding
#print axioms JsProof.Test262.ThrowValue.Reader
#print axioms JsProof.Test262.ThrowValue.atom
#print axioms JsProof.Test262.ThrowValue.term
#print axioms JsProof.Test262.ThrowValue.combine
#print axioms JsProof.Test262.ThrowValue.simple
#print axioms JsProof.Test262.ThrowValue.expression
#print axioms JsProof.Test262.ThrowValue.define
#print axioms JsProof.Test262.ThrowValue.start
#print axioms JsProof.Test262.ThrowValue.guardClause
#print axioms JsProof.Test262.ThrowValue.sameClause
#print axioms JsProof.Test262.ThrowValue.trial
#print axioms JsProof.Test262.ThrowValue.series
#print axioms JsProof.Test262.ThrowValue.mark
#print axioms JsProof.Test262.ThrowValue.parse
#print axioms JsProof.Test262.ThrowValue.Pass
#print axioms JsProof.Test262.ThrowValue.pass_both
#print axioms JsProof.Test262.ThrowValue.replay
#print axioms JsProof.Test262.ThrowValue.Tests.selected
#print axioms JsProof.Test262.ThrowValue.Tests.numeric
#print axioms JsProof.Test262.ThrowValue.Tests.lazy
#print axioms JsProof.Test262.ThrowValue.Tests.missing
#print axioms JsProof.Test262.ThrowValue.Tests.minusZero
#print axioms JsProof.Test262.ThrowValue.Tests.notANumber
#print axioms JsProof.Test262.ThrowValue.Tests.nanSame
#print axioms JsProof.Test262.ThrowValue.Tests.changed
#print axioms JsProof.Test262.ThrowValue.Tests.missingCatch
#print axioms JsProof.Test262.ThrowValue.Tests.newlineThrow
#print axioms JsProof.Test262.ThrowValue.Tests.trailing
#print axioms JsProof.Test262.ThrowValue.Tests.ambiguous
#print axioms JsProof.Test262.ThrowValue.Tests.shadow
