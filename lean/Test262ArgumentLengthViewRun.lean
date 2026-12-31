import Test262ArgumentLengthViewRead

/-! Observe all four calls for either strictness, with one explicit conditional locale result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨x,l⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,j⟩ := Bool.and_eq_true_iff.mp x
  obtain ⟨c,a⟩ := Bool.and_eq_true_iff.mp x
  exact fun s => ⟨local_ok c s,transfer a s,joinedAs (of_decide_eq_true j) s,
    localizedAs (of_decide_eq_true l) s⟩

end JsProof.Test262.ArgumentLengthView
