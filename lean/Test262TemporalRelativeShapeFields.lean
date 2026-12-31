import Test262TemporalRelativeShapeCall

/-!
GetTemporalRelativeToOption defaults to ISO on a missing calendar, prepares all twelve sorted names and only then calls CalendarResolveFields. The first missing requirement is year, day or the pair of month and monthCode. The check admits empty objects and irrelevant plural years.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeShape
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Atom Bag Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Home Operands Constructed Second)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

open TemporalTypes (Seen Stored admissible scan)
variable {xs : Bag}

def keys := TemporalTypes.fields false .zonedDateTime

theorem sorted : keys = [.day,.hour,.microsecond,.millisecond,.minute,.month,.monthCode,
    .nanosecond,.offset,.second,.timeZone,.year] := rfl

-- The plural property is an ordinary own property with no entry in
-- PrepareCalendarFields. It cannot substitute for a missing singular year.
theorem skipped : Part.years ∉ keys := by decide

inductive Missing (xs : Bag) : Part → Prop where
  | year : TemporalTypes.lookup .year xs = none → Missing xs .year
  | day : (TemporalTypes.lookup .year xs).isSome = true → TemporalTypes.lookup .day xs = none → Missing xs .day
  | month : (TemporalTypes.lookup .year xs).isSome = true → (TemporalTypes.lookup .day xs).isSome = true →
      TemporalTypes.lookup .month xs = none → TemporalTypes.lookup .monthCode xs = none → Missing xs .month

def absent (xs : Bag) :=
  (TemporalTypes.lookup .year xs).isNone || (TemporalTypes.lookup .day xs).isNone ||
    ((TemporalTypes.lookup .month xs).isNone && (TemporalTypes.lookup .monthCode xs).isNone)

theorem missing (ok : absent xs = true) : ∃ k, Missing xs k := by
  unfold absent at ok
  cases y : TemporalTypes.lookup .year xs with
  | none => exact ⟨_,.year y⟩
  | some _ =>
    cases d : TemporalTypes.lookup .day xs with
    | none => exact ⟨_,.day (by rw [y];rfl) d⟩
    | some _ =>
      rw [y,d] at ok
      change ((TemporalTypes.lookup .month xs).isNone && (TemporalTypes.lookup .monthCode xs).isNone) = true at ok
      obtain ⟨h,c⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨_,.month (by rw [y];rfl) (by rw [d];rfl)
        (Option.isNone_iff_eq_none.mp h) (Option.isNone_iff_eq_none.mp c)⟩

def incomplete (xs : Bag) :=
  admissible [.day,.month,.year,.years] xs && (TemporalTypes.lookup .calendar xs).isNone &&
    decide (scan xs keys = some .proceed) && absent xs

inductive ConversionError (r : Realm) (xs : Bag) (w : World S) : V → Fault → Prop where
  | required {id k} : Stored r xs id w → w.internal id = none →
      Seen w id .calendar none → TemporalTypes.Access w id xs keys .proceed →
      Missing xs k → ConversionError r xs w (.object id) .type

theorem conversion (h : Stored r xs i w) (clean : TemporalTypes.Clean r w)
    (ok : incomplete xs = true) : ConversionError r xs w (.object i) .type := by
  simp only [incomplete,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,cal⟩,valid⟩,req⟩ := ok
  obtain ⟨_,failure⟩ := missing req
  have read := h.read clean .calendar
  rw [Option.isNone_iff_eq_none.mp cal] at read
  exact .required h h.2 read (TemporalTypes.access h clean (of_decide_eq_true valid)) failure

end JsProof.Test262.TemporalRelativeShape
