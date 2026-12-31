import ObjectTemporalRelativeTypeUnits

/-!
Duration.compare with no relative date. The all-fields equality shortcut precedes the calendar guard. Exact integers retain differences below one binary64 unit in the final nanosecond comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationOrder
open Values (Number Text)
open RelativeType (calendar largest first nonzero)

inductive Result where
  | missing
  | number (value : Int)
  deriving Repr, DecidableEq, Lean.ToExpr

def order (x y : Int) : Int := if x < y then -1 else if y < x then 1 else 0

inductive Compares (x y : Int) : Int → Prop where
  | less : x < y → Compares x y (-1)
  | same : x = y → Compares x y 0
  | greater : y < x → Compares x y 1

theorem ordered (x y : Int) : Compares x y (order x y) := by
  unfold order
  split
  · exact .less (by assumption)
  · next le =>
    split
    · exact .greater (by assumption)
    · next ge => exact .same (Int.le_antisymm (Int.le_of_not_gt ge) (Int.le_of_not_gt le))

def calendarInput (a b : Duration) := calendar (largest a) || calendar (largest b)

theorem calendar_iff (a b : Duration) :
    calendarInput a b = true ↔ nonzero a ∨ nonzero b := by
  rw [calendarInput,Bool.or_eq_true,first,first]

def resolve (a b : Duration) : Result :=
  if a = b then .number 0
  else if calendarInput a b then .missing
  else .number (order a.normalized b.normalized)

theorem missing_iff (a b : Duration) :
    resolve a b = .missing ↔ a ≠ b ∧ (nonzero a ∨ nonzero b) := by
  rw [← calendar_iff,resolve]
  split
  · next eq => exact iff_of_false (by intro h; cases h) (fun h => h.1 eq)
  · next diff =>
    split
    · next need => exact iff_of_true rfl ⟨diff,need⟩
    · next skip => exact iff_of_false (by intro h; cases h) (fun h => skip h.2)

/-- Without calendar units, adding the 24-hour days recovers the exact
    count already bounded during construction, including either sign. -/
structure Fixed (d : Duration) (n : Int) : Prop where
  exactNs : n = d.days * nsPerDay +
    ((d.hours * 3600 + d.minutes * 60 + d.seconds) * nsPerSecond +
      d.milliseconds * 1000000 + d.microseconds * 1000 + d.nanoseconds)
  representable : n.natAbs < 1000000000 * 2^53

theorem fixed {d : Duration} (ok : d.valid = true) : Fixed d d.normalized :=
  ⟨by simp only [Duration.normalized,Int.add_assoc],
    (Duration.within ok).2.2.2⟩

inductive Computes (a b : Duration) : Result → Prop where
  | identical : a = b → Computes a b (.number 0)
  | requires : a ≠ b → (nonzero a ∨ nonzero b) → Computes a b .missing
  | exactTime {x y n} : a ≠ b → ¬ (nonzero a ∨ nonzero b) →
      Fixed a x → Fixed b y → Compares x y n → Computes a b (.number n)

theorem computes {a b : Duration} (left : a.valid = true) (right : b.valid = true) :
    Computes a b (resolve a b) := by
  unfold resolve
  split
  · exact .identical (by assumption)
  · next diff =>
    split
    · next hit => exact .requires diff ((calendar_iff _ _).mp hit)
    · next absent =>
      exact .exactTime diff (fun h => absent ((calendar_iff _ _).mpr h))
        (fixed left) (fixed right) (ordered ..)

end JsProof.Objects.Temporal.DurationOrder
