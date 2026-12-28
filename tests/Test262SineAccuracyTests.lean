import Test262SineAccuracy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.SineAccuracy.Tests

open Values (Number)

theorem atThreshold :
    diagnostic (testFunction (Number.fromMagnitude false 0x3e1a36e2eb1c432d)) =
      some (limit,true) := by kernel_rfl

theorem belowThreshold :
    diagnostic (testFunction (Number.fromMagnitude false 0x3e0a36e2eb1c432d)) =
      some (Number.fromMagnitude false 0x3ee0000000000000,false) := by kernel_rfl

private def readsThreshold (text : String) : Bool :=
  match lex text with
  | .ok ts => match AsyncFromSync.take threshold ts with
    | some [] => true
    | _ => false
  | .error _ => false

theorem boundary : readsThreshold ">= 1/65536.0" = true := by kernel_rfl

theorem rejectBoundaryChange :
    [">= 1/65537.0","> 1/65536.0","> = 1/65536.0",">= 1/65536.0+1"].any readsThreshold =
      false := by kernel_rfl

theorem rejectMalformedFactory :
    SineClosure.Read.factory [⟨.word "function",false⟩] = none := rfl

theorem notAScript : matchesScript [] = false := rfl

end JsProof.Test262.SineAccuracy.Tests

#print axioms JsProof.Test262.SineAccuracy.pi
#print axioms JsProof.Test262.SineAccuracy.period
#print axioms JsProof.Test262.SineAccuracy.limit
#print axioms JsProof.Test262.SineAccuracy.constants
#print axioms JsProof.Test262.SineAccuracy.absolute
#print axioms JsProof.Test262.SineAccuracy.special
#print axioms JsProof.Test262.SineAccuracy.Trial
#print axioms JsProof.Test262.SineAccuracy.trial
#print axioms JsProof.Test262.SineAccuracy.Trace
#print axioms JsProof.Test262.SineAccuracy.trial_iff
#print axioms JsProof.Test262.SineAccuracy.total
#print axioms JsProof.Test262.SineAccuracy.Trace.unique
#print axioms JsProof.Test262.SineAccuracy.fires
#print axioms JsProof.Test262.SineAccuracy.fires_iff
#print axioms JsProof.Test262.SineAccuracy.safe_iff
#print axioms JsProof.Test262.SineAccuracy.global
#print axioms JsProof.Test262.SineAccuracy.Completion
#print axioms JsProof.Test262.SineAccuracy.Outcome
#print axioms JsProof.Test262.SineAccuracy.finish
#print axioms JsProof.Test262.SineAccuracy.run
#print axioms JsProof.Test262.SineAccuracy.Condition
#print axioms JsProof.Test262.SineAccuracy.result
#print axioms JsProof.Test262.SineAccuracy.registered
#print axioms JsProof.Test262.SineAccuracy.normal_iff
#print axioms JsProof.Test262.SineAccuracy.thrown_iff
#print axioms JsProof.Test262.SineAccuracy.testFunction
#print axioms JsProof.Test262.SineAccuracy.diagnostic
#print axioms JsProof.Test262.SineAccuracy.increment
#print axioms JsProof.Test262.SineAccuracy.greaterEqual
#print axioms JsProof.Test262.SineAccuracy.piece
#print axioms JsProof.Test262.SineAccuracy.scan
#print axioms JsProof.Test262.SineAccuracy.lex
#print axioms JsProof.Test262.SineAccuracy.sample
#print axioms JsProof.Test262.SineAccuracy.script
#print axioms JsProof.Test262.SineAccuracy.matchesScript
#print axioms JsProof.Test262.SineAccuracy.matches_iff
#print axioms JsProof.Test262.SineAccuracy.Classifies
#print axioms JsProof.Test262.SineAccuracy.Diagnostic
#print axioms JsProof.Test262.SineAccuracy.fullyClassified
#print axioms JsProof.Test262.SineAccuracy.classify
#print axioms JsProof.Test262.SineAccuracy.replay
#print axioms JsProof.Test262.SineAccuracy.Tests.atThreshold
#print axioms JsProof.Test262.SineAccuracy.Tests.belowThreshold
#print axioms JsProof.Test262.SineAccuracy.Tests.boundary
#print axioms JsProof.Test262.SineAccuracy.Tests.rejectBoundaryChange
#print axioms JsProof.Test262.SineAccuracy.Tests.rejectMalformedFactory
#print axioms JsProof.Test262.SineAccuracy.Tests.notAScript
