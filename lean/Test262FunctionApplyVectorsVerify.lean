import Test262FunctionApplyVectorsProgram

/-! The first regions do not leak references to the array-like objects or function environments. The captured arguments accessor instance stays live across the final three transfers. -/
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

theorem scope_ok {q} (ok : (prefixCheck q).isSome = true) : CallsPassed q := by
  cases done : prefixCheck q with
  | none => rw [done] at ok; cases ok
  | some s => exact calls done

theorem mappedRows {r} (ok : (finish r).isSome = true) : Finished r := by
  cases done : finish r with
  | none => rw [done] at ok; cases ok
  | some s => exact finished done

theorem ordered {p : Program} (bad : rejects p.failures = true)
    (sc : (prefixCheck p.scope).isSome = true)
    (first : accepts p.direct = true) (second : accepts p.fallback = true)
    (maps : (finish p.maps).isSome = true) : Verified p :=
  ⟨FunctionCallVectors.printable,rejections bad,scope_ok sc,converted first,converted second,
    mappedRows maps⟩

end JsProof.Test262.FunctionApplyVectors
