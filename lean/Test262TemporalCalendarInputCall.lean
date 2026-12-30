import Test262TemporalCalendarInputResult

/-!
Distinguish a non-string missing the required internal slots from
a string naming an unavailable calendar. Slots survive evaluation of
the rest of the array. A fresh error must inherit the expected constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {a : Intrinsics} {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

def Success (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (q : Route)
    (i : ObjectId) (x : Text) (w t : World S) :=
  Dispatch strict r q i (q.args (text x)) w ∧ CalendarInput.Derivation env x q.method ∧
    ∃ v j, Prepared w i q v ∧ Result r a q w v j t

theorem success (strict : Bool) (env : CalendarId.Host) (h : Context r a q i w)
    (ok : usesISO q.method x = true) :
    ∃ t, Success strict env r a q i x w t ∧ w.extendsHeap t := by
  obtain ⟨v,supplied,fam,valid⟩ := prepare h
  obtain ⟨j,t,hit,ext⟩ := fresh h fam valid
  exact ⟨_,⟨dispatch h strict _,CalendarInput.iso ok env,v,j,supplied,hit⟩,ext⟩

inductive Invalid (env : CalendarId.Host) (method : Bool) (w : World S) : V → Fault → Prop where
  | wrong {z} : TemporalCalendar.Wrong w z → Invalid env method w z .type
  | unavailable {s} : (¬ CalendarInput.Available env method s) →
      Invalid env method w (text s) .range

variable {z : V} {m : Bool} {row : Row}

theorem Invalid.later (h : Invalid env m w z f) (e : w.extendsHeap t) : Invalid env m t z f := by
  cases h with
  | wrong bad => exact .wrong (bad.preserved e)
  | unavailable bad => exact .unavailable bad

theorem invalid (env : CalendarId.Host) (made : TemporalCalendar.Make r w row.sample z t)
    (bad : fails m f row = true) : Invalid env m t z f := by
  rw [fails,Bool.and_eq_true] at bad
  obtain ⟨_,test⟩ := bad
  have which : (∃ s, row.sample = .scalar (.text s)) ∨
      (decide (f = Fault.type) && TemporalCalendar.accepts true .type row.sample) = true := by
    cases eq : row.sample with
    | scalar d =>
      rw [eq] at test
      cases d with
      | text s => exact .inl ⟨s,rfl⟩
      | _ => exact .inr test
    | _ => rw [eq] at test; exact .inr test
  rcases which with ⟨s,eq⟩ | other
  · rw [eq] at test made
    change (decide (f = Fault.range) && rejected m s) = true at test
    rw [Bool.and_eq_true,decide_eq_true_eq] at test
    cases made
    rw [test.1]
    exact .unavailable (CalendarInput.denied test.2 env)
  · rw [Bool.and_eq_true,decide_eq_true_eq] at other
    rw [other.1]
    cases made.failure other.2 env with
    | wrong no => exact .wrong no

def Throws (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (q : Route)
    (i : ObjectId) (f : Fault) (z : V) (w t : World S) :=
  Dispatch strict r q i (q.args z) w ∧ (∃ v, Prepared w i q v) ∧
    Invalid env q.method w z f ∧ TemporalTypes.Caught r a.errors w t f

theorem throws (strict : Bool) (h : Context r a q i w) (no : Invalid env q.method w z f) :
    ∃ t, Throws strict env r a q i f z w t ∧ w.extendsHeap t := by
  obtain ⟨_,prepared,_⟩ := prepare h
  obtain ⟨t,caught,ext⟩ := h.live.caught f
  exact ⟨_,⟨dispatch h strict _,⟨_,prepared⟩,no,caught⟩,ext⟩

end JsProof.Test262.TemporalCalendarInput
