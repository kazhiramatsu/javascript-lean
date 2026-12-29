import Test262TemporalMergeRead

/-!
Reference day of a PlainYearMonth. Project the two ISO day digits
that the pinned helper reads. With a null argument, convert the same
calendar month to PlainDate at day one before reading its ISO day.
For UTC, projecting to PlainDateTime leaves local fields unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

def datePart (v : DateValue) := v.place.date v.calendarYear

def dayDigits (d : Date) : Nat × Nat := (d.day/10,d.day%10)

def readDigits (d : Date) : Nat :=
  (dayDigits d).1*10 + (dayDigits d).2

theorem day_digits (d : Date) : readDigits d = d.day := by
  change d.day / 10 * 10 + d.day % 10 = _
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

def toDate (v : DateValue) (s : Civil.System) : Fields :=
  (v.fields .yearMonth).merge s.eras {day := some 1}

def reference (v : DateValue) (p : Program) (deriveDay : Bool) : Bool :=
  if p.kind ≠ .yearMonth then !deriveDay
  else if !deriveDay then decide (readDigits (datePart v) = 1)
  else
    let f := toDate v p.system
    match f.build p.system .date with
    | none => false
    | some d => decide (d.place.day = 1 ∧ readDigits (datePart v) = (datePart d).day)

def ReferenceDay (v : DateValue) (p : Program) (deriveDay : Bool) : Prop :=
  if p.kind ≠ .yearMonth then deriveDay = false
  else if !deriveDay then (datePart v).day = 1
  else ∃ d, Resolved (toDate v p.system) p.system .date d ∧
    d.place.day = 1 ∧ (datePart v).day = (datePart d).day

theorem reference_day {v : DateValue} {p : Program} {b : Bool} (ok : reference v p b) :
    ReferenceDay v p b := by
  unfold reference at ok
  unfold ReferenceDay
  split
  · next h =>
    rw [ite_eq_left h] at ok
    cases b <;> first | rfl | contradiction
  · next h =>
    rw [ite_eq_right h] at ok
    split
    · next g =>
      rw [ite_eq_left g,day_digits] at ok
      exact of_decide_eq_true ok
    · next g =>
      rw [ite_eq_right g] at ok
      cases hc : (toDate v p.system).build p.system .date with
      | none => simp only [hc] at ok; contradiction
      | some d =>
        simp only [hc,day_digits] at ok
        exact ⟨d,resolve hc,of_decide_eq_true ok⟩

def project (k : CalendarYear.Kind) (v : DateValue) : Payload :=
  match k with
  | .zoned => .dateTime (datePart v) CalendarYear.clock
  | _ => v.payload k

def plain (k : CalendarYear.Kind) : CalendarYear.Kind :=
  if k = .zoned then .dateTime else k

def Expected.ok (e : Expected) (p : Program) (v : DateValue) : Bool :=
  decide (v.read p.system p.kind = e.view) && reference v p e.deriveDay

structure Observed (e : Expected) (p : Program) (v : DateValue) : Prop where
  reference : ReferenceDay v p e.deriveDay
  type : (project p.kind v).family = (plain p.kind).family
  fields : decode p.system p.kind v.place.year (project p.kind v) = some e.view
  time : clockNs (project p.kind v) = e.view.time.map (fun t => (↑t.ns : Int))

theorem projection (k : CalendarYear.Kind) (v : DateValue) :
    (project k v).family = (plain k).family ∧
    CalendarYear.dayOf (project k v) = CalendarYear.dayOf (v.payload k) ∧
    clockNs (project k v) = clockNs (v.payload k) := by
  cases k with
  | zoned =>
    exact ⟨rfl,(CalendarYear.local_day .zoned (datePart v)).symm,
      (localClock .zoned (datePart v)).symm⟩
  | _ => exact ⟨rfl,rfl,rfl⟩

theorem observed {e : Expected} {v : DateValue} {p : Program} {f : Fields}
    (built : Resolved f p.system p.kind v) (h : e.ok p v) : Observed e p v := by
  obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp h
  have view : v.read p.system p.kind = e.view := of_decide_eq_true eq
  obtain ⟨ty,day,clock⟩ := projection p.kind v
  obtain ⟨fields,time⟩ := built.read
  refine ⟨reference_day h,ty,?_,?_⟩
  · unfold decode at fields ⊢
    rw [day,← view]
    exact fields
  · rw [clock,← view,time]

end JsProof.Test262.TemporalMerge
