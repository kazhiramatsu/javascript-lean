import Test262TemporalZonedEventsRead

/-!
Each method has a distinct postcondition. Comparing a pair
orders the two epoch coordinates. Equality preserves the calendar
and UTC identity requirement. A fixed zone has no requested
transition. Rounding returns a representable UTC instant.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)
open TemporalFieldEvents (Resolved present)
open TemporalBuiltin (PrototypeSlot ValueSlot)

inductive Result (log : Events) : Action → Prop where
  | compare {a b x y} : Both a b log →
      Resolved .zonedDateTime false a (.zonedUTC x) →
      Resolved .zonedDateTime false b (.zonedUTC y) →
      ((x < y ∧ order x y = -1) ∨ (x = y ∧ order x y = 0) ∨ (y < x ∧ order x y = 1)) →
      Result log (.compare a b)
  | equals {i b x y} : start i x → Seen b fields log →
      Resolved .zonedDateTime false b (.zonedUTC y) →
      (ISO.Reading.same ⟨.zonedUTC x,.utc⟩ ⟨.zonedUTC y,.utc⟩ = true ↔ x = y) →
      Result log (.equals i b)
  | transition {i b x forward} : start i x → Seen b transitionSteps log →
      direction b = some forward → (∀ t, ¬TemporalZonedEvents.transition utcOffset x t forward) →
      Result log (.transition i b)
  | round {i b unused x y} : start i x → Seen b roundSteps log → Rounded x b y →
      Result log (.round i b unused)

theorem equals_iff (x y : Int) :
    ISO.Reading.same ⟨.zonedUTC x,.utc⟩ ⟨.zonedUTC y,.utc⟩ = true ↔ x = y := by
  rw [ISO.same_iff]
  exact ⟨fun h => Payload.zonedUTC.inj h.1,fun eq => ⟨congrArg Payload.zonedUTC eq,.inr rfl⟩⟩

theorem evaluated {p} (ok : check p = true) : p.call.target.Listed ∧ Result p.log p.call := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨TemporalBuiltin.listed ok.1,?_⟩
  have h := ok.2
  cases a : p.call with
  | compare one two =>
    rw [a,ready,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨_,x⟩ := present h.1.2
    obtain ⟨_,y⟩ := present h.2
    exact .compare (both h.1.1) (supplied x) (supplied y) (compared _ _)
  | equals i b =>
    rw [a,ready,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨_,x⟩ := present h.1.2
    obtain ⟨_,y⟩ := present h.2
    exact .equals (started x) (seen h.1.1) (supplied y) (equals_iff _ _)
  | transition i b =>
    rw [a,ready,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨_,x⟩ := present h.1.2
    obtain ⟨_,y⟩ := present h.2
    exact .transition (started x) (seen h.1.1) y (fun t => fixed_offset 0 _ t _)
  | round i b spare =>
    rw [a,ready,Bool.and_eq_true] at h
    cases f : source i with
    | none => rw [f] at h; cases h.2
    | some x =>
      rw [f] at h
      obtain ⟨_,y⟩ := present (x := round x b) h.2
      exact .round (started f) (seen h.1) (rounded y)

end JsProof.Test262.TemporalZonedEvents
