import ObjectTemporalCivilMetricSeries

/-!
Recover a month width by searching from the day read from the payload.
The source month is used to build the receiver, never for the getter.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.Temporal
open Civil
open CalendarYear (Series dayOf dateAt)

def CalendarYear.Series.widths : Series → Nat → List Nat
  | .fixed c => c.widths
  | .lunar c _ => fun y => (Metric.plan c y).widths

namespace CalendarSpan

def start : Series → Nat → Int
  | .fixed c => c.epoch
  | .lunar c _ => fun y => (Metric.plan c y).start

def day (c : Series) (y i : Nat) :=
  start c y + ↑(CalendarMonth.offset (c.widths y) i)

def covered (c : Series) (y i : Nat) :=
  match c with
  | .fixed a => a.covers y
  | .lunar a short => !short && Metric.checked a y (day c y i) (Metric.plan a y)

def payload (c : Series) (k : CalendarYear.Kind) (y i : Nat) := k.make (dateAt (day c y i))

def valid (c : Series) (k : CalendarYear.Kind) (y i : Nat) : Bool :=
  let d := dateAt (day c y i)
  covered c y i && (d.valid && (decide (d.epochDays = day c y i) && (k.make d).valid))

def Observed (c : Series) (v : Payload) (n : Nat) :=
  match c with
  | .fixed a => CalendarMonth.Observed a v n
  | .lunar a _ =>
    ∃ d y r, dayOf v = some d ∧ Metric.locate a d = some (y,r) ∧
      CalendarMonth.find r.widths (d-r.start).toNat = some n

structure First (c : Series) (k : CalendarYear.Kind) (y i n : Nat) (v : Payload) : Prop where
  source : covered c y i = true
  width : CalendarMonth.width (c.widths y) i = some n
  positive : 0 < n
  iso : ∃ d : Date, d.valid = true ∧ d.epochDays = day c y i ∧ k.make d = v
  valid : v.valid = true
  kind : v.family = k.family
  localDay : dayOf v = some (day c y i)

variable {c : Series} {k : CalendarYear.Kind} {y i n : Nat} {v : Payload}

theorem first (ok : valid c k y i = true) (hit : CalendarMonth.width (c.widths y) i = some n)
    (pos : 0 < n) : First c k y i n (payload c k y i) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨within,good,back,ready⟩ := ok
  exact ⟨within,hit,pos,⟨_,good,back,rfl⟩,ready,CalendarYear.correct_family _ _,
    by rw [payload,CalendarYear.local_day,back]⟩

theorem getter (h : First c k y i n v) (z : Nat) : Observed c v z ↔ z = n := by
  cases c with
  | fixed a =>
    have before : CalendarMonth.First a k y i n v :=
      ⟨h.source,h.width,h.positive,h.iso,h.valid,h.kind,h.localDay⟩
    exact CalendarMonth.getter before z
  | lunar a b =>
    have within := (Bool.and_eq_true_iff.mp h.source).2
    have atDay := (Metric.covers within).found
    let s := Series.lunar a b
    have got : CalendarMonth.find (s.widths y) (day s y i - start s y).toNat = some n := by
      rw [day,Int.add_comm,Int.add_sub_cancel,Int.toNat_natCast]
      exact (CalendarMonth.contains h.width h.positive).2
    constructor
    · rintro ⟨d,u,r,eq,mem,res⟩
      obtain rfl := Option.some.inj (eq.symm.trans h.localDay)
      have same := Option.some.inj (mem.symm.trans atDay)
      cases same
      exact Option.some.inj (res.symm.trans got)
    · rintro rfl
      exact ⟨_,_,_,h.localDay,atDay,got⟩

end CalendarSpan
end JsProof.Objects.Temporal
