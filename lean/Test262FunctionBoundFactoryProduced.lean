import Test262FunctionBoundFactoryComparison

/-! The Array.of run produces an execution via the shared index-write and final-length relation. -/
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

theorem of_returns {on e} (ok : checkOf on e = true) : OfReturns on e := by
  unfold checkOf at ok
  cases ran : viaOf on e with
  | none => rw [ran] at ok; cases ok
  | some r =>
    obtain ⟨site,status,t⟩ := r
    rw [ran] at ok
    cases site <;> try cases ok
    cases status with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨yes,values⟩ := Bool.and_eq_true_iff.mp ok
        have eq : i = 6 := of_decide_eq_true yes
        subst i
        exact ⟨t,Iteration.ArrayOf.run_iff.mp ran,agrees values⟩
      | _ => cases ok
    | _ => cases ok

def check (p : Program) :=
  checkFrom false p.fromArgs && (checkOf false p.ofArgs && p.typeError)

def Examined (p : Program) (k : Layer) :=
  FromReturns k.kind.constructor p.fromArgs ∧ OfReturns k.kind.constructor p.ofArgs ∧
  Available k ∧ p.typeError = true

theorem examined {p} (ok : check p = true) (k : Layer) : Examined p k := by
  obtain ⟨left,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨right,reason⟩ := Bool.and_eq_true_iff.mp rest
  unfold Examined
  rw [(nonconstructor k).1]
  exact ⟨from_returns left,of_returns right,capabilities k,reason⟩

end JsProof.Test262.FunctionBoundFactory
