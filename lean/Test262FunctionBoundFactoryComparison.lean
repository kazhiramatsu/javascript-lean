import Test262FunctionBoundFactoryFactories

/-! A successful Array.from has exhausted the source and materialized the requested dense result in the first fresh slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

theorem from_returns {on e} (ok : checkFrom on e = true) : FromReturns on e := by
  unfold checkFrom at ok
  cases ran : viaFrom on e with
  | none => rw [ran] at ok; cases ok
  | some r =>
    obtain ⟨phase,status,t⟩ := r
    rw [ran] at ok
    cases phase <;> try cases ok
    cases status with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨clean,values⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨eq,done,good⟩ := of_decide_eq_true clean
        subst i
        exact ⟨t,Iteration.ArrayFrom.sound ran,done,good,agrees values⟩
      | _ => cases ok
    | _ => cases ok

end JsProof.Test262.FunctionBoundFactory
