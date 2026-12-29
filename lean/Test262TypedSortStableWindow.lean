import Test262Reflexivity

/-!
A table may be certified in small blocks before the computationally
heavy constructor and arithmetic modules are imported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable



def window (p : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => p i && window p (i+1) n

theorem in_window {p : Nat → Bool} {i j n : Nat} (ok : window p i n = true)
    (lo : i ≤ j) (hi : j < i+n) : p j = true := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    rw [window,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le lo with rfl|lt
    · exact ok.1
    · apply ih ok.2 lt
      rw [Nat.add_right_comm];exact hi

structure Covers (p : Nat → Bool) (i n : Nat) : Prop where
  valid : window p i n = true

theorem window_join {p : Nat → Bool} {i m n : Nat}
    (left : window p i m = true) (right : window p (i+m) n = true) :
    window p i (m+n) = true := by
  induction m generalizing i with
  | zero => rw [Nat.zero_add];exact right
  | succ m ih =>
    rw [window,Bool.and_eq_true] at left
    rw [Nat.succ_add,window,left.1]
    apply ih left.2
    rw [Nat.add_right_comm,Nat.add_assoc]
    exact right

theorem combine {p : Nat → Bool} {i m n : Nat}
    (left : Covers p i m) (right : Covers p (i+m) n) :
    Covers p i (m+n) := ⟨window_join left.valid right.valid⟩

def AllSmall (p : Nat → Bool) := ∀ n, n < 128 → p n = true

theorem by_window {p : Nat → Bool} (table : Covers p 0 128) :
    AllSmall p := fun n h => in_window table.valid (Nat.zero_le n) h
end JsProof.Test262.TypedSortStable
