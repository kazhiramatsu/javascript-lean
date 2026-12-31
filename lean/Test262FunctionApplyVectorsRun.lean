import Test262FunctionApplyVectorsVerify

/-! Accept all declarations and assertions together. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)
open FunctionCallVectors (primitive sameStart message startFunction count catchLoop family opening)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨rest,maps⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rest,b⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨rest,a⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨bad,scope⟩ := Bool.and_eq_true_iff.mp rest
  exact ordered bad scope a b maps

end JsProof.Test262.FunctionApplyVectors
