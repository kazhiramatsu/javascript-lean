import Test262TemporalOrdinalSyntax

/-!
When a leap month disappears in the target year, reject overflow
precedes the addition of any remaining months. The proof of failure
therefore has no dependency on a destination ordinal or day width.
The receiver projection uses midnight when its bag omits the time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOrdinal
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open CalendarYear (dayOf)
open Civil.Shift (sourceCode)

def stamp (k : CalendarYear.Kind) (d : Date) (h : Nat) : Payload :=
  match k with
  | .date => .date d
  | .dateTime => .dateTime d {hour := h}
  | .yearMonth => .yearMonth d
  | .zoned => .zonedUTC (d.utc {hour := h})

theorem sameDay (k : CalendarYear.Kind) (d : Date) {h : Nat} (bounded : h < 24) :
    dayOf (stamp k d h) = dayOf (k.make d) := by
  rw [CalendarYear.local_day]
  cases k
  · rfl
  · rfl
  · rfl
  · have hi : (↑(Time.ns {hour := h}) : Int) < nsPerDay := by
      have bound : Time.ns {hour := h} < 24*60*60*1000*1000*1000 := by
        change h * 60 * 60 * 1000 * 1000 * 1000 < _
        have minutes := Nat.mul_lt_mul_of_pos_right bounded (by decide : 0 < 60)
        have seconds := Nat.mul_lt_mul_of_pos_right minutes (by decide : 0 < 60)
        have milli := Nat.mul_lt_mul_of_pos_right seconds (by decide : 0 < 1000)
        have micro := Nat.mul_lt_mul_of_pos_right milli (by decide : 0 < 1000)
        exact Nat.mul_lt_mul_of_pos_right micro (by decide : 0 < 1000)
      exact Int.ofNat_lt.mpr bound
    change some ((d.epochDays * nsPerDay + ↑(Time.ns {hour := h})) / nsPerDay) = _
    rw [Int.add_comm,Int.add_mul_ediv_right _ _ (by decide),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hi,Int.zero_add]

def payload (p : Program) (v : DateValue) :=
  stamp p.params.kind (v.place.date v.calendarYear) (p.hour.getD 0)

theorem family (p : Program) (v : DateValue) :
    (payload p v).family = p.params.kind.family := by
  unfold payload
  cases p.params.kind <;> rfl

def period : Text → Option Amount
  | 80::rest => do
    let (years,t) ← FullDuration.component 89 rest
    let (months,[]) ← FullDuration.component 77 t | none
    return {years := years,months := months}
  | _ => none

structure Parsed (s : Text) (d : Amount) : Prop where
  components : ∃ rest y t m, s = 80::rest ∧ FullDuration.component 89 rest = some (y,t) ∧
    FullDuration.component 77 t = some (m,[]) ∧ d = {years := y,months := m}

theorem parsed {s : Text} {d : Amount} (ok : period s = some d) : Parsed s d := by
  unfold period at ok
  split at ok
  · obtain ⟨⟨y,t⟩,a,ok⟩ := Shift.unpack ok
    obtain ⟨⟨m,_|_⟩,b,ok⟩ := Shift.unpack ok
    · cases ok
      exact ⟨_,y,t,m,rfl,a,b,rfl⟩
    · contradiction
  · contradiction

def missing (p : Params) (v : DateValue) (sub : Bool) (d : Amount) : Bool :=
  let code := sourceCode v
  let dest := v.place.year + (d.orient sub).years
  d.allowed p.kind && code.leap && decide (v.calendarYear.ordinal code = some v.place.month) &&
    match p.system.plan dest with
    | none => false
    | some z => (z.ordinal code).isNone

structure Missing (p : Params) (v : DateValue) (sub : Bool) (d : Amount) : Prop where
  allowed : d.allowed p.kind
  leap : (sourceCode v).leap
  ordinal : v.calendarYear.ordinal (sourceCode v) = some v.place.month
  absent : ∃ z, p.system.plan (v.place.year + (d.orient sub).years) = some z ∧
    z.ordinal (sourceCode v) = none

theorem absent {p v sub d} (ok : missing p v sub d) : Missing p v sub d := by
  unfold missing at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,hit⟩ := ok
  split at hit
  · contradiction
  · next z h => exact ⟨a,b,c,z,h,Option.isNone_iff_eq_none.mp hit⟩

theorem Missing.independent {p v sub d} (h : Missing p v sub d) {e : Amount}
    (ok : e.allowed p.kind) (same : (e.orient sub).years = (d.orient sub).years) :
    Missing p v sub e := by
  refine ⟨ok,h.leap,h.ordinal,?_⟩
  rw [same]
  exact h.absent

end JsProof.Test262.TemporalOrdinal
