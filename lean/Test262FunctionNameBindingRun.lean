import Test262FunctionNameBindingSite

/-! Certification requires all assertion sites and all rows in source order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨rest,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rest
  exact combined a b c

end JsProof.Test262.FunctionNameBinding
