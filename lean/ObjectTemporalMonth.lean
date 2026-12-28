import ObjectTemporalYearProjection

/-!
The length of a calendar month is read back from the ISO payload.
The observation below looks for the interval containing a given day.
It does not take a month number or the original property bag as input.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarMonth
open CalendarYear

def width : List Nat → Nat → Option Nat
  | [],_ => none
  | n::_,0 => some n
  | _::rest,i+1 => width rest i

/-- Zero-based offset, from the start of the year. -/
def offset (widths : List Nat) (i : Nat) := (widths.take i).sum

/-- Search by local day rather than by input field name. -/
def find : List Nat → Nat → Option Nat
  | [],_ => none
  | n :: rest,d => if d < n then some n else find rest (d-n)

variable {widths : List Nat} {i n : Nat}

theorem contains (hit : width widths i = some n) (pos : 0 < n) :
    offset widths i < widths.sum ∧ find widths (offset widths i) = some n := by
  induction widths generalizing i with
  | nil => cases i <;> contradiction
  | cons a ws ih =>
    cases i with
    | zero =>
      change some a = some n at hit
      obtain rfl := Option.some.inj hit
      exact ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right a ws.sum),ite_eq_left pos⟩
    | succ j =>
      change width ws j = some n at hit
      obtain ⟨lt,e⟩ := ih hit
      have next : offset (a::ws) (j+1) = a + offset ws j := List.sum_cons
      rw [next,List.sum_cons,find,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right a _)),
        Nat.add_sub_cancel_left]
      exact ⟨Nat.add_lt_add_left lt _,e⟩

def day (c : Calendar) (y i : Nat) := c.epoch y + ↑(offset (c.widths y) i)
def payload (c : Calendar) (k : CalendarYear.Kind) (y i : Nat) := k.make (dateAt (day c y i))

def valid (c : Calendar) (k : CalendarYear.Kind) (y i : Nat) : Bool :=
  let d := dateAt (day c y i)
  c.covers y && (d.valid && (decide (d.epochDays = day c y i) && (k.make d).valid))

def Observed (c : Calendar) (v : Payload) (n : Nat) :=
  ∃ d y, dayOf v = some d ∧ c.Contains y d ∧ find (c.widths y) (d-c.epoch y).toNat = some n

structure First (c : Calendar) (k : CalendarYear.Kind) (y i n : Nat) (v : Payload) : Prop where
  covers : c.covers y = true
  width : width (c.widths y) i = some n
  positive : 0 < n
  iso : ∃ d : Date, d.valid = true ∧ d.epochDays = day c y i ∧ k.make d = v
  valid : v.valid = true
  kind : v.family = k.family
  localDay : dayOf v = some (day c y i)

variable {c : Calendar} {k : CalendarYear.Kind} {y : Nat} {v : Payload}

theorem first (ok : valid c k y i = true) (hit : width (c.widths y) i = some n)
    (pos : 0 < n) : First c k y i n (payload c k y i) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨within,good,back,ready⟩ := ok
  exact ⟨within,hit,pos,⟨_,good,back,rfl⟩,ready,correct_family _ _,
    by rw [payload,local_day,back]⟩

theorem getter (h : First c k y i n v) (z : Nat) : Observed c v z ↔ z = n := by
  obtain ⟨lt,atDay⟩ := contains h.width h.positive
  have bounded : c.Contains y (day c y i) := by
    refine ⟨Int.le_add_of_nonneg_right (Int.natCast_nonneg _),?_⟩
    have before := Int.ofNat_lt.mpr lt
    rw [← distance] at before
    rw [day,Int.add_comm]
    have le := Int.add_lt_add_right before (c.epoch y)
    rw [Int.sub_add_cancel] at le
    exact le
  have got : find (c.widths y) (day c y i - c.epoch y).toNat = some n := by
    rw [day,Int.add_comm,Int.add_sub_cancel,Int.toNat_natCast]
    exact atDay
  constructor
  · rintro ⟨d,u,eq,mem,res⟩
    obtain rfl := Option.some.inj (eq.symm.trans h.localDay)
    obtain rfl := unique mem bounded
    exact Option.some.inj (res.symm.trans got)
  · rintro rfl
    exact ⟨_,_,h.localDay,bounded,got⟩

end JsProof.Objects.Temporal.CalendarMonth
