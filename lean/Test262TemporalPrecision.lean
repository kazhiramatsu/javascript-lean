import Test262TemporalPrecisionParse

/-!
The source certificate includes an actual execution of the complete
program in addition to its theorem for every live pristine realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)

def Certified (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helper strict p ∧
    ∃ r fn, ∃ w z : World Unit, Live r (p.context helper).site w ∧ Pristine r fn w ∧
      Runs strict (p.context helper) r fn [] p.steps w z ∧ w.extendsHeap z

theorem certify {helper strict source} (ok : Pass helper strict source) :
    Certified helper strict source := by
  obtain ⟨ts,p,tokens,parsed,valid⟩ := ok
  exact ⟨ts,p,tokens,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalPrecision
