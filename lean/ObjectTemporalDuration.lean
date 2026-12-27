import ObjectTemporalISO

/-!
Duration validation after per-argument conversion to integral Numbers.
The signed count of nanoseconds is computed with exact integers.
A year, month or week is not a fixed-length duration.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal

structure Duration where
  years : Int := 0
  months : Int := 0
  weeks : Int := 0
  days : Int := 0
  hours : Int := 0
  minutes : Int := 0
  seconds : Int := 0
  milliseconds : Int := 0
  microseconds : Int := 0
  nanoseconds : Int := 0
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Duration

def fields (d : Duration) : List Int :=
  [d.years,d.months,d.weeks,d.days,d.hours,d.minutes,d.seconds,d.milliseconds,
    d.microseconds,d.nanoseconds]

def normalized (d : Duration) : Int :=
  d.days * nsPerDay + (d.hours * 3600 + d.minutes * 60 + d.seconds) * nsPerSecond +
    d.milliseconds * 1000000 + d.microseconds * 1000 + d.nanoseconds

def directions (xs : List Int) : Bool :=
  xs.all (fun n => decide (0 ≤ n)) || xs.all (fun n => decide (n ≤ 0))

def valid (d : Duration) : Bool :=
  directions d.fields && decide (d.years.natAbs < 2^32 ∧ d.months.natAbs < 2^32 ∧
    d.weeks.natAbs < 2^32 ∧ d.normalized.natAbs < 1000000000 * 2^53)

theorem all_check {xs : List Int} (p : Int → Prop) [DecidablePred p] :
    xs.all (fun n => decide (p n)) = true ↔ ∀ n, n ∈ xs → p n := by
  induction xs with
  | nil => exact ⟨fun _ _ mem => (by cases mem),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨hit,tail⟩ n mem
      cases mem with
      | head => exact hit
      | tail _ more => exact tail _ more
    · intro all
      exact ⟨all _ (.head _),fun _ mem => all _ (.tail _ mem)⟩

theorem directions_iff (xs : List Int) :
    directions xs = true ↔ (∀ n, n ∈ xs → 0 ≤ n) ∨ (∀ n, n ∈ xs → n ≤ 0) := by
  rw [directions,Bool.or_eq_true,all_check,all_check]

theorem mixed {d : Duration} {a b : Int} (x : a ∈ d.fields) (y : b ∈ d.fields)
    (neg : a < 0) (pos : 0 < b) : d.valid = false := by
  cases h : d.valid with
  | false => rfl
  | true =>
    rw [valid,Bool.and_eq_true,directions_iff] at h
    rcases h.1 with up | down
    · exact False.elim ((Int.not_le_of_gt neg) (up a x))
    · exact False.elim ((Int.not_le_of_gt pos) (down b y))

theorem within {d : Duration} (ok : d.valid = true) :
    d.years.natAbs < 2^32 ∧ d.months.natAbs < 2^32 ∧
    d.weeks.natAbs < 2^32 ∧ d.normalized.natAbs < 1000000000 * 2^53 := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

end Duration

end JsProof.Objects.Temporal
