import ObjectTemporalCivilDifferenceCompare

/-!
A position carries a continuation for all further offsets in the
direction of travel. This permits adjacent month probes to reuse a
crossed year without weakening the original, step-by-step relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Difference
open Shift (Amount Valid target Chosen sourceCode)
open Options (Measure)
open CalendarYear (Kind)
open Balance (Slot Moved Axis adjacent)

def next (back : Bool) (i : Int) := if back then i - 1 else i + 1

def offset (back : Bool) (i : Int) (n : Nat) := if back then i - (n : Int) else i + (n : Int)

def Future (s : System) (back : Bool) (y i : Int) (x : Slot) :=
  ∀ (n : Nat) {z : Slot}, Moved s .months x.year (offset back x.index n) z →
    Moved s .months y (offset back i n) z

theorem zero (back : Bool) (i : Int) : offset back i 0 = i := by
  cases back <;> simp [offset]

theorem succ (back : Bool) (i : Int) (n : Nat) :
    offset back (next back i) n = offset back i (n+1) := by
  cases back
  · simp only [offset,next,Bool.false_eq_true,↓reduceIte,Int.natCast_add,Int.natCast_one]
    rw [Int.add_assoc,Int.add_comm 1]
  · simp only [offset,next,↓reduceIte,Int.natCast_add,Int.natCast_one]
    rw [Int.sub_sub,Int.add_comm 1]

variable {s : System} {back : Bool} {x w : Slot} {y i : Int} {z before after : Year}

theorem Future.advance (prev : Future s back y i x)
    (step : Future s back x.year (next back x.index) w) : Future s back y (next back i) w := by
  intro n z h
  have g := step n h
  rw [succ] at g ⊢
  exact prev (n+1) g

theorem sameYear (s : System) (back : Bool) (y i : Int) (z : Year) :
    Future s back y i ⟨y,z,i⟩ := fun _ _ h => h

theorem commute (x y z : Int) : x - y + z = x + z - y := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.add_assoc,Int.add_comm (-y),Int.add_assoc]

theorem earlier (p : s.plan y = some z) (low : i < 0) (prior : s.plan (y-1) = some before)
    (touch : adjacent before z) :
    Future s true y i ⟨y-1,before,i + Axis.months.span before⟩ := by
  intro n u h
  change Moved s .months (y-1) (i + Axis.months.span before - (n : Int)) u at h
  apply Moved.left p (Int.lt_of_le_of_lt (Int.sub_le_self i (Int.natCast_nonneg n)) low) prior touch
  rw [commute]
  exact h

theorem later (p : s.plan y = some z) (low : 0 ≤ i) (high : Axis.months.span z ≤ i)
    (following : s.plan (y+1) = some after) (touch : adjacent z after) :
    Future s false y i ⟨y+1,after,i - Axis.months.span z⟩ := by
  intro n u h
  change Moved s .months (y+1) (i - Axis.months.span z + (n : Int)) u at h
  have grows := Int.le_add_of_nonneg_right (a := i) (Int.natCast_nonneg n)
  apply Moved.right p (Int.le_trans low grows) (Int.le_trans high grows) following touch
  rw [commute] at h
  exact h

end JsProof.Objects.Temporal.Civil.Difference
