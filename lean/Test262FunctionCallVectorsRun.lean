import Test262FunctionCallVectorsScript

/-! Complete all statements in source order, including all callback invocations and argument comparisons. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨guards,runs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨arity,bad⟩ := Bool.and_eq_true_iff.mp guards
  refine ⟨metadata,printable,arity,each denied bad,?_⟩
  cases done : execute p with
  | none => rw [done] at runs; cases runs
  | some r =>
    obtain ⟨s,first,more⟩ := Assign.bind_some_iff.mp done
    obtain ⟨t,second,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨u,third,fourth⟩ := Assign.bind_some_iff.mp more
    exact ⟨s,t,u,r,executed first,executed second,executed third,executed fourth⟩

end JsProof.Test262.FunctionCallVectors
