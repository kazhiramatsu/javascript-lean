import Test262TemporalSubclass
import FlowTemporalShiftSeriesReturn
import FlowTemporalBuiltinFile

/-!
Observations for Temporal subclass tests. Compare field lists using exact
binary64 literals. In the zoned case inspect the epoch and check the civil
projection against the actual time-zone offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

open TemporalShiftSeriesComposition (verify verify_iff)

def observe (y : ResultValue) : Expect → Code S Unit
  | .helper fn xs => verify y.payload fn xs
  | .dated fn xs calendar =>
    seq (verify y.payload fn xs) (ensure (decide (dateCalendar y.payload = some calendar)))
  | .epoch n => ensure (decide (y.payload = .instant n))
  | .civil n d t cal =>
    seq (ensure (decide (y.payload = .zonedUTC n))) <|
      seq (ensure (d.dateTime t)) <|
        seq (ensure (decide (d.utc t = wall n y.zone))) <|
          ensure (decide (cal = none ∨ cal = some (ascii "iso8601")))

theorem observe_iff : Flow.Runs sys (observe y e) w () t ↔ Observed y e ∧ w = t := by
  cases e with
  | helper fn xs =>
    rw [observe,verify_iff]
    refine and_congr_left' ⟨.helper,?_⟩
    intro h
    cases h; assumption
  | dated fn xs cal =>
    rw [observe,seq_iff]
    constructor
    · rintro ⟨_,got,test⟩
      obtain ⟨seen,rfl⟩ := verify_iff.mp got
      obtain ⟨calendar,rfl⟩ := ensure_iff.mp test
      exact ⟨.dated seen (of_decide_eq_true calendar),rfl⟩
    · rintro ⟨seen,rfl⟩
      cases seen with
      | dated fields calendar =>
        exact ⟨w,verify_iff.mpr ⟨fields,rfl⟩,ensure_iff.mpr ⟨decide_eq_true calendar,rfl⟩⟩
  | epoch n =>
    rw [observe,ensure_iff,decide_eq_true_eq]
    refine and_congr_left' ⟨.instant,?_⟩
    intro h
    cases h; assumption
  | civil n d time cal =>
    rw [observe,test_step,decide_eq_true_eq,test_step,test_step,decide_eq_true_eq,
      ensure_iff,decide_eq_true_eq]
    constructor
    · exact fun ⟨payload,valid,localTime,calendar,eq⟩ =>
        ⟨.zoned payload valid localTime calendar,eq⟩
    · rintro ⟨seen,rfl⟩
      cases seen with
      | zoned a b c d => exact ⟨a,b,c,d,rfl⟩

end JsProof.Test262.TemporalSubclassComposition
