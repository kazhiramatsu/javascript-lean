import ObjectLiteralReplaceAttempt

/-! The existing regexp search stops on the same earliest occurrence
as StringIndexOf. A failed search includes the final empty suffix when
the incoming lastIndex is still in bounds. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)

variable {s q : Text} {start i j : Nat} {r : RegExpCore.Result}

theorem retry (less : i < s.length) (no : ¬At s q i)
    (tail : Scanned (code q) (i+1) (s.drop (i+1)) r) :
    Scanned (code q) i (s.drop i) r := by
  have failed := miss (Nat.le_of_lt less) no
  rw [← List.drop_drop] at tail
  cases suffix : s.drop i with
  | nil => exact False.elim (Nat.not_le_of_gt less (List.drop_eq_nil_iff.mp suffix))
  | cons u rest =>
    rw [suffix] at failed tail
    exact .retry failed rfl tail

theorem walk (lo : start ≤ i) (hi : i ≤ s.length)
    (earlier : ∀ j, start ≤ j → j < i → ¬At s q j)
    (last : Scanned (code q) i (s.drop i) r) :
    Scanned (code q) start (s.drop start) r := by
  obtain ⟨n,eq⟩ := Nat.le.dest lo
  clear lo
  induction n generalizing start with
  | zero => rw [Nat.add_zero] at eq; exact eq.symm ▸ last
  | succ n ih =>
    have lt : start < i := eq ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n)
    apply retry (Nat.lt_of_lt_of_le lt hi) (earlier start (Nat.le_refl _) lt)
    exact ih (fun j le => earlier j (Nat.le_trans (Nat.le_succ _) le))
      ((Nat.succ_add start n).trans eq)

theorem first_match (first : First s q start i) :
    Scanned (code q) start (s.drop start) (some (entry s q i)) :=
  walk first.1 (Occurrence.bounded first.2.1) first.2.2 (.found (hit first.2.1))

theorem no_match (within : start ≤ s.length)
    (noneHere : ∀ j, start ≤ j → ¬At s q j) :
    Scanned (code q) start (s.drop start) none := by
  apply walk within (Nat.le_refl _) (fun j lo _ => noneHere j lo)
  have failed := miss (Nat.le_refl _) (noneHere s.length within)
  rw [List.drop_length] at failed ⊢
  exact .exhausted failed

theorem start_index (q : Text) (bound : start ≤ ArraySearch.limit) :
    (code q).start (.ofNat start) = start := ArraySearch.length_nat bound

theorem selected (bound : start ≤ ArraySearch.limit) (first : First s q start i) :
    (code q).Selected s (.ofNat start) (some (entry s q i)) := by
  unfold RegExpCore.Code.Selected
  rw [start_index q bound]
  dsimp only
  rw [ite_eq_left (Nat.le_trans first.1 (Occurrence.bounded first.2.1))]
  exact first_match first

theorem exhausted (bound : start ≤ ArraySearch.limit)
    (empty : ∀ j, start ≤ j → ¬At s q j) :
    (code q).Selected s (.ofNat start) none := by
  unfold RegExpCore.Code.Selected
  rw [start_index q bound]
  dsimp only
  split
  next inside => exact no_match inside empty
  · rfl

end JsProof.Objects.LiteralReplace
