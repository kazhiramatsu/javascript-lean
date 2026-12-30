import Test262DateOffsetGridQuad

/-! Fraction boundaries are floors after exact dyadic division by
eight. They cover every first index and end strictly below 40. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)
open Dates.VisitLoop (Then)
variable {S : Type}

def boundary (p : Nat) := p * size / 8
def start (p : Nat) := boundary (p - 1)
def width (p : Nat) := boundary p - start p
def cells (p : Nat) := cost (width p) 1
def visits (p : Nat) := size * 7 + cost (width p) 10
def tests (p : Nat) := size * 0 + cost (width p) 4
def work (o : Object) (p : Nat) : Action S :=
  Then (mapAll o) (partition o (start p) (width p))

inductive Part : Nat → Prop where
  | one : Part 1
  | two : Part 2
  | three : Part 3
  | four : Part 4
  | five : Part 5
  | six : Part 6
  | seven : Part 7
  | eight : Part 8

theorem part (lower : 1 ≤ p) (upper : p ≤ 8) : Part p := by
  rcases p with _|_|_|_|_|_|_|_|_|p
  · cases lower
  all_goals first | constructor | skip
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 p) (Nat.lt_of_succ_le upper))

theorem span (h : Part p) : start p + width p = boundary p ∧
    boundary p ≤ size ∧ p * size ≤ 312 ∧
    (p = 1 ∧ width p = 4 ∨ 2 ≤ p ∧ width p = 5) := by
  cases h <;> decide

theorem totals (h : Part p) : visits p = 273 + 10 * cells p ∧ tests p = 4 * cells p ∧
    (if p = 1 then cells p = 237276 ∧ visits p = 2373033 ∧ tests p = 949104
    else cells p = 296595 ∧ visits p = 2966223 ∧ tests p = 1186380) := by
  cases h <;> decide

theorem covered_prefix (upper : p ≤ 8) (hi : i < boundary p) :
    ∃ q, Part q ∧ start q ≤ i ∧ i < boundary q := by
  induction p with
  | zero => cases hi
  | succ p ih =>
    cases Nat.lt_or_ge i (boundary p) with
    | inl small => exact ih (Nat.le_trans (Nat.le_succ _) upper) small
    | inr large => exact ⟨_,part (Nat.succ_pos p) upper,large,hi⟩

theorem covered (hi : i < size) : ∃ q, Part q ∧ start q ≤ i ∧ i < boundary q :=
  covered_prefix (Nat.le_refl 8) hi

theorem exact_cost (o : Object) (h : Part p) :
    Exact (S:=S) (work o p) (visits p) (tests p) :=
  (map_exact o).then_do (block_exact o (Nat.le_trans (Nat.le_of_eq (span h).1) (span h).2.1))

theorem measured_at {o : Object} {w t : World S} (run : work o p w t d c)
    (hi : i < size) : ∃ a b : World S, baseline o i a b 7 0 := by
  obtain ⟨_,_,_,_,_,first,_,_,_⟩ := run
  obtain ⟨a,b,_,_,hit⟩ := reached_full first hi
  obtain ⟨rfl,rfl,_⟩ := (baseline_exact o hi).bounded hit
  exact ⟨a,b,hit⟩

theorem all_indices {o : Object} {w t : World S} (run : work o p w t d c) (h : Part p)
    (lo : start p ≤ i) (hi : i < boundary p) (hj : j < size) (hk : k < size)
    (hm : m < size) : ∃ a b : World S, cell o i j k m a b 10 4 := by
  obtain ⟨_,_,_,_,_,_,last,_,_⟩ := run
  rw [← (span h).1] at hi
  exact each last (Nat.le_trans (Nat.le_of_eq (span h).1) (span h).2.1) lo hi hj hk hm

end JsProof.Test262.DateOffsetGrid
