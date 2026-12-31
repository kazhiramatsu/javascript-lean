import Test262FunctionProxyMetadataSequence

/-! The proxy proof and the subsequent ordinary metadata trace share no reachable target. Both sections are required to pass if present. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

structure Program where
  header : Header
  suffix : List Action
  deriving Lean.ToExpr

def check (p : Program) :=
  independent p.suffix && ((exercise p.header).isSome && (run p.suffix initial).isSome)

def Verified (p : Program) :=
  Initial ∧ Independent p.suffix ∧
    (∃ h, Observed p.header h) ∧ (∃ t, Steps p.suffix initial t)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨safe,checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨proxy,direct⟩ := Bool.and_eq_true_iff.mp checks
  refine ⟨ready,separated safe,?_,?_⟩
  · cases ran : exercise p.header with
    | some h => exact ⟨h,observed ran⟩
    | none => rw [ran] at proxy; cases proxy
  · cases ran : run p.suffix initial with
    | some t => exact ⟨t,executed ran⟩
    | none => rw [ran] at direct; cases direct

end JsProof.Test262.FunctionProxyMetadata
