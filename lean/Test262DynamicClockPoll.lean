import NumberOrder

/-!
ECMA-262 (16th edition) §§6.1.6.1.8, 14.7.3, 21.4.3.1.
The model admits nonnegative UTC millisecond readings within the Date range.
Elapsed times are exact under the separate order conditions below. Date.now
does not supply a monotonicity or an eventual-progress guarantee.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicClock
open Values

/-- Call 0 is the script's start, call 1 is the module's start. Call i+2 is
    the i-th poll if reached. The single callback call follows the last poll. -/
abbrev Clock := Nat → Nat

def dateBound : Nat := 8640000000000000

def inner (c : Clock) (i : Nat) := c (i+2) - c 1

def outer (c : Clock) (last : Nat) := c (last+3) - c 0

def Bounded (c : Clock) := ∀ i, c i ≤ dateBound

/-- The wall-clock order is a host hypothesis, separate from eventual
    progress. A finite observed prefix may be extended by its last value. -/
structure Ordered (c : Clock) : Prop where
  bounds : Bounded c
  monotone : ∀ {i j}, i ≤ j → c i ≤ c j

def Progress (c : Clock) := ∃ i, 100 < inner c i

def threshold (n : Nat) : Bool := (Number.ofNat n).gt (Number.ofNat 100)

def within (inside outside : Nat) : Bool :=
  (Number.ofNat inside).le (Number.ofNat outside)

variable {c : Clock} {i j last fuel : Nat}

theorem bounded_number (h : Bounded c) (i : Nat) : c i ≤ 2^53 :=
  Nat.le_trans (h i) (show dateBound ≤ 2^53 by decide)

/-- In the admitted range the exact real difference is representable.
    The equality is in binary64 units of 2⁻¹⁰⁷⁴, including +0. -/
theorem exact_difference (h : Bounded c) (time : c i ≤ c j) :
    (Number.ofNat (c i)).finiteUnits = some (false,c i * 2^1074) ∧
    (Number.ofNat (c j)).finiteUnits = some (false,c j * 2^1074) ∧
    (Number.ofNat (c j - c i)).finiteUnits = some (false,c j * 2^1074 - c i * 2^1074) ∧
    (c j - c i) + c i = c j := by
  refine ⟨Number.natural_exact (bounded_number h i), Number.natural_exact (bounded_number h j),
    ?_, Nat.sub_add_cancel time⟩
  rw [Number.natural_exact (Nat.le_trans (Nat.sub_le _ _) (bounded_number h j)), Nat.sub_mul]

theorem threshold_iff (n : Nat) : threshold n = true ↔ 100 < n := by
  unfold threshold
  rw [Number.natural_gt_bound _ (by decide), decide_eq_true_eq]

theorem within_iff (h : Bounded c) (last : Nat) :
    within (inner c last) (outer c last) = true ↔ inner c last ≤ outer c last := by
  unfold within inner outer
  rw [Number.natural_le (Nat.le_trans (Nat.sub_le _ _) (bounded_number h (last+2)))
    (Nat.le_trans (Nat.sub_le _ _) (bounded_number h (last+3))), decide_eq_true_eq]

theorem enclosed (h : Ordered c) (last : Nat) :
    within (inner c last) (outer c last) = true := by
  apply (within_iff h.bounds last).mpr
  exact Nat.le_trans (Nat.sub_le_sub_right (h.monotone (Nat.le_succ (last+2))) _)
    (Nat.sub_le_sub_left (h.monotone (Nat.zero_le 1)) _)

/-- Normal completion continues the loop. Only the taken break ends it. -/
inductive Poll (clock : Clock) : Nat → Nat → Prop where
  | stop {i : Nat} : threshold (inner clock i) = true → Poll clock i i
  | next {i last : Nat} : threshold (inner clock i) = false → Poll clock (i+1) last → Poll clock i last

def run (clock : Clock) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, start =>
    if threshold (inner clock start) then some start else run clock n (start+1)

theorem Poll.first (p : Poll c i last) :
    i ≤ last ∧ 100 < inner c last ∧ ∀ j, i ≤ j → j < last → inner c j ≤ 100 := by
  induction p with
  | stop t =>
    exact ⟨Nat.le_refl _, (threshold_iff _).mp t,
      fun _ lower upper => False.elim ((Nat.not_lt.mpr lower) upper)⟩
  | @next i last t _ ih =>
    refine ⟨Nat.le_trans (Nat.le_succ i) ih.1, ih.2.1, ?_⟩
    intro j lower upper
    rcases Nat.eq_or_lt_of_le lower with same | before
    · subst j
      apply Nat.le_of_not_gt
      intro positive
      rw [(threshold_iff _).mpr positive] at t
      contradiction
    · exact ih.2.2 j before upper

theorem Poll.unique (p : Poll c i last) (q : Poll c i j) : last = j := by
  rcases Nat.lt_trichotomy last j with earlier | same | later
  · exact False.elim ((Nat.not_lt.mpr (q.first.2.2 _ p.first.1 earlier)) p.first.2.1)
  · exact same
  · exact False.elim ((Nat.not_lt.mpr (p.first.2.2 _ q.first.1 later)) q.first.2.1)

theorem run_sound (h : run c fuel i = some last) : Poll c i last ∧ last < i + fuel := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h
    cases t : threshold (inner c i) with
    | false =>
      rw [t, ite_eq_right (by decide : ¬ false = true)] at h
      obtain ⟨p, bound⟩ := ih h
      rw [Nat.succ_add] at bound
      exact ⟨.next t p, bound⟩
    | true =>
      rw [t, ite_eq_left rfl] at h
      cases h
      exact ⟨.stop t, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩

theorem Poll.complete (p : Poll c i last) (bound : last < i + fuel) : run c fuel i = some last := by
  induction p generalizing fuel with
  | @stop i t =>
    cases fuel with
    | zero => exact False.elim (Nat.lt_irrefl _ bound)
    | succ n => rw [run, t, ite_eq_left rfl]
  | @next i last t q ih =>
    cases fuel with
    | zero => exact False.elim ((Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ i) q.first.1)) bound)
    | succ n =>
      rw [run, t, ite_eq_right (by decide : ¬ false = true)]
      apply ih
      rw [Nat.succ_add]
      exact bound

theorem run_iff : run c fuel i = some last ↔ Poll c i last ∧ last < i + fuel :=
  ⟨run_sound, fun h => h.1.complete h.2⟩

theorem poll_by (crossed : 100 < inner c (i+j)) : ∃ last, Poll c i last := by
  induction j generalizing i with
  | zero => exact ⟨_, .stop ((threshold_iff _).mpr crossed)⟩
  | succ n ih =>
    cases t : threshold (inner c i) with
    | true => exact ⟨_,.stop t⟩
    | false =>
      have later : 100 < inner c (i+1+n) := by rw [Nat.succ_add]; exact crossed
      obtain ⟨k, p⟩ := ih later
      exact ⟨k,.next t p⟩

theorem progress : (∃ last, Poll c 0 last) ↔ Progress c := by
  constructor
  · rintro ⟨i, p⟩
    exact ⟨i, p.first.2.1⟩
  · rintro ⟨i, crossed⟩
    apply poll_by (j := i)
    rw [Nat.zero_add]
    exact crossed

theorem frozen (time fuel : Nat) : run (fun _ => time) fuel 0 = none := by
  cases h : run (fun _ => time) fuel 0 with
  | none => rfl
  | some i =>
    have crossed := (run_sound h).1.first.2.1
    change 100 < time - time at crossed
    rw [Nat.sub_self] at crossed
    exact False.elim (Nat.not_lt_zero _ crossed)

end JsProof.Test262.DynamicClock
