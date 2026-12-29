import ObjectTemporalCivilDifferenceSearch

/-!
Once the year and month trials stop, the remaining distance is measured
from the constrained day. On this axis a week always advances seven
days. Division supplies exactly the last successful week trial. The day
trials consume the remainder and the next one crosses the target.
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

structure Last (limit width n : Nat) : Prop where
  accepted : ∀ i, i ≤ n → width * i ≤ limit
  crossed : limit < width * (n+1)

theorem Last.unique {limit width m n : Nat} (a : Last limit width m)
    (b : Last limit width n) : m = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge (a.accepted _ lt) b.crossed)
  · exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge (b.accepted _ lt) a.crossed)

theorem byDivision (n width : Nat) (pos : 0 < width) : Last n width (n / width) :=
  ⟨fun _ h => Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le _ _),
    Nat.lt_mul_div_succ n pos⟩

def signed (back : Bool) (n : Nat) : Int := if back then -(n : Int) else n

def weeks (u : Measure) (n : Nat) := if u = .week then n / 7 else 0

def days (u : Measure) (n : Nat) := if u = .week then n % 7 else n

def distance (a b : DateValue) (x : Shift.Target) :=
  epoch b - (x.slot.plan.start + x.base a)

def assemble (back : Bool) (u : Measure) (y m : Int) (n : Nat) : Amount :=
  ⟨y,m,signed back (weeks u n),signed back (days u n)⟩

theorem splitDays (u : Measure) (n : Nat) : 7 * weeks u n + days u n = n := by
  unfold weeks days
  split
  · rw [Nat.add_comm]
    exact Nat.mod_add_div n 7
  · exact Nat.zero_add _

theorem elapsed (back : Bool) (u : Measure) (y m : Int) (n : Nat) :
    (assemble back u y m n).elapsed = signed back n := by
  have h := congrArg (fun i : Nat => (i : Int)) (splitDays u n)
  rw [Int.natCast_add,Int.natCast_mul] at h
  cases back
  · exact h
  · change 7 * -(weeks u n : Int) + -(days u n : Int) = -(n : Int)
    rw [Int.mul_neg,← Int.neg_add]
    exact congrArg Neg.neg h

structure Tail (u : Measure) (back : Bool) (n : Nat) (d : Amount) : Prop where
  whole : u = .week → Last n 7 d.weeks.natAbs
  skip : u ≠ .week → d.weeks = 0
  rest : Last (n - 7 * d.weeks.natAbs) 1 d.days.natAbs
  balanced : d.elapsed = signed back n
  signW : signed back d.weeks.natAbs = d.weeks
  signD : signed back d.days.natAbs = d.days

theorem magnitude (back : Bool) (n : Nat) : (signed back n).natAbs = n := by
  cases back
  · rfl
  · exact Int.natAbs_neg (n : Int)

theorem tail (back u y m n) : Tail u back n (assemble back u y m n) := by
  refine ⟨?_,?_,?_,elapsed back u y m n,?_,?_⟩
  · intro week
    simp only [assemble,magnitude,weeks,week,ite_true]
    exact byDivision n 7 (by decide)
  · intro other
    simp only [assemble,weeks,ite_eq_right other]
    cases back <;> rfl
  · have eq : n - 7 * weeks u n = days u n := by
      exact Nat.sub_eq_of_eq_add ((splitDays u n).symm.trans (Nat.add_comm _ _))
    simp only [assemble,magnitude,eq]
    exact ⟨fun i h => (Nat.one_mul i).symm ▸ h,by rw [Nat.one_mul];exact Nat.lt_succ_self _⟩
  · simp only [assemble,magnitude]
  · simp only [assemble,magnitude]

end JsProof.Objects.Temporal.Civil.Difference
