import Test262SmTypedSortedDifference

/-!
Operational generators for the two input loops. At every position the written value is i+1 or n-i. Sorting either sequence produces exactly the same ascending interval, by induction on the length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


open TypedArrays.NatSort (sort Sorted)

def rising (base : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (base+1)::rising (base+1) n

def falling : Nat → List Nat
  | 0 => []
  | n+1 => (n+1)::falling n

def initial (down : Bool) (n : Nat) := if down then falling n else rising 0 n

theorem asc_size (base n : Nat) : (rising base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => rw [rising,List.length_cons,ih]

theorem size (down : Bool) (n : Nat) : (initial down n).length = n := by
  cases down
  · exact asc_size 0 n
  · change (falling n).length = n
    induction n with
    | zero => rfl
    | succ n ih => rw [falling,List.length_cons,ih]

theorem asc_small {base n : Nat} (lt : base+n < 256) : Small (rising base n) := by
  induction n generalizing base with
  | zero => intro _ h;cases h
  | succ n ih =>
    intro x h
    rw [rising] at h
    cases h with
    | head => exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_pos _) _) lt
    | tail _ mem => exact ih (by rw [Nat.add_right_comm];exact lt) x mem

theorem desc_small {n : Nat} (lt : n < 256) : Small (falling n) := by
  induction n with
  | zero => intro _ h;cases h
  | succ n ih =>
    intro x h
    rw [falling] at h
    cases h with
    | head => exact lt
    | tail _ mem => exact ih (Nat.lt_of_succ_lt lt) x mem

theorem small (down : Bool) (lt : n < 256) : Small (initial down n) := by
  cases down
  · exact asc_small (by rw [Nat.zero_add];exact lt)
  · exact desc_small lt

theorem asc_index (base : Nat) (bound : i < n) :
    atIndex ((rising base n).map cell) i = some (cell (base+i+1)) := by
  induction n generalizing i base with
  | zero => cases bound
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [rising,List.map_cons,atIndex,ih _ (Nat.lt_of_succ_lt_succ bound),Nat.add_right_comm base 1,Nat.add_assoc base i 1]

theorem desc_index (bound : i < n) :
    atIndex ((falling n).map cell) i = some (cell (n-i)) := by
  induction n generalizing i with
  | zero => cases bound
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [falling,List.map_cons,atIndex,ih (Nat.lt_of_succ_lt_succ bound),Nat.add_sub_add_right]

theorem asc_sort (base n : Nat) : sort grade (rising base n) = rising base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [rising,sort,ih]
    cases n with
    | zero => rfl
    | succ n =>
      rw [rising,TypedArrays.NatSort.insert,ite_eq_left
        (show grade (base+1) ≤ grade (base+1+1) from Int.ofNat_le.mpr (Nat.le_succ _))]

theorem largest (base n : Nat) :
    TypedArrays.NatSort.insert grade (base+n+1) (rising base n) = rising base (n+1) := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have gt : grade (base+1) < grade (base+(n+1)+1) :=
      Int.ofNat_lt.mpr (Nat.succ_lt_succ (Nat.lt_add_of_pos_right (Nat.succ_pos _)))
    rw [rising,rising,TypedArrays.NatSort.insert,
      ite_eq_right (Int.not_le_of_gt gt)]
    have shifted := ih (base+1)
    rw [Nat.add_right_comm base 1,Nat.add_assoc base n 1] at shifted
    rw [shifted]

theorem desc_sort (n : Nat) : sort grade (falling n) = rising 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [falling,sort,ih]
    have last := largest 0 n
    rw [Nat.zero_add] at last
    exact last

theorem ordered (down : Bool) (lt : n < 256) :
    Sorted false grade (initial down n) (rising 0 n) cmp := by
  have ok := complete (small down lt)
  have eq : sort grade (initial down n) = rising 0 n := by
    cases down
    · exact asc_sort 0 n
    · exact desc_sort n
  rw [eq] at ok
  exact ok

end JsProof.Test262.SmTypedSorted
