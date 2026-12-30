import ObjectRegExpContextExec

/-! Bound the number of nested RepeatMatcher frames by the remaining
subject length for a mandatory, consuming atom. The argument does not
depend on the numeric magnitude of the repetition bounds. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000
namespace JsProof.Objects.RegExpShortInput
open Values (Text Number)
open RegExpCore (Matcher Continue Cursor Repeat Pattern initial)
open RegExpContext (Rule Term Modes compile Tried)

def Consumes (m : Matcher) : Prop :=
  ∀ x k, (∀ y : Cursor, y.rest.length < x.rest.length → k y = none) → m x k = none

theorem character (accept : Nat → Bool) : Consumes (RegExpCore.character accept) := by
  intro x k h
  rw [RegExpCore.character]
  cases rest : x.rest with
  | nil => rfl
  | cons c tail =>
    change (if accept c then k (x.advance tail) else none) = none
    split
    · apply h
      rw [rest]
      exact Nat.lt_succ_self _
    · rfl

def Enough (lo : Nat) (hi : Option Nat) : Prop := ∀ a, hi = some a → lo ≤ a

theorem smaller (bounds : Enough n hi) : Enough (n-1) (RegExpCore.decrease hi) := by
  intro a eq
  cases hi with
  | none => cases eq
  | some last =>
    cases eq
    exact Nat.sub_le_sub_right (bounds last rfl) _

theorem stop {r : Repeat} (consume : Consumes r.body) {x : Cursor}
    (bounds : Enough lo hi) (short : x.rest.length < lo)
    (depth : x.rest.length < fuel) (k : Continue) :
    r.loop fuel lo hi x k = none := by
  induction fuel generalizing x lo hi k with
  | zero => exact False.elim (Nat.not_lt_zero _ depth)
  | succ fuel ih =>
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) short
    have more : hi ≠ some 0 := fun found => Nat.not_le_of_gt pos (bounds 0 found)
    rw [Repeat.loop,Repeat.frame,ite_eq_right more,ite_eq_left (Nat.ne_of_gt pos),Repeat.step]
    apply consume
    intro y less
    rw [ite_eq_right (fun eq => Nat.ne_of_gt pos eq.1)]
    apply ih (smaller bounds)
    · exact Nat.lt_of_lt_of_le less (Nat.le_sub_one_of_lt short)
    · exact Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ depth)

theorem cutoff {r : Repeat} (consume : Consumes r.body)
    (bounds : Enough lo hi) {x : Cursor} (short : x.rest.length < lo) (k : Continue) :
    r.run lo hi x k = none ∧ r.loop (x.rest.length + 1) lo hi x k = none :=
  ⟨stop consume bounds short (Nat.lt_succ_of_le (Nat.le_add_left _ _)) k,
    stop consume bounds short (Nat.lt_succ_self _) k⟩

end JsProof.Objects.RegExpShortInput
