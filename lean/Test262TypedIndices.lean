import Test262TypedSearchKey

/-! Larger finite index certificates for dense methods. Each block certifies
the UTF-16 key, canonical numeric route, exact binary64 index and its sign. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedIndices

open Objects TypedArrays TypedSearch

def table (base : Nat) : Nat → Bool
  | 0 => true
  | count+1 => table base count && checkedKey (base+count)

theorem certified {base count i : Nat} (ok : table base count = true)
    (lo : base ≤ i) (hi : i < base+count) : checkedKey i = true := by
  induction count with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ n ih =>
    obtain ⟨prior,final⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | less
    · rw [eq];exact final
    · exact ih prior less

theorem key {i : Nat} (yes : checkedKey i = true) : KeyProof i := by
  rw [checkedKey] at yes
  obtain ⟨tag,integer,sign⟩ := of_decide_eq_true yes
  exact ⟨TypedArrayIndex.classified_iff.mp tag,
    fun _ _ size bound => ⟨ByteConversions.integer_iff.mp integer,sign,_,size,bound⟩⟩

theorem block0 : table 0 16 = true := by decide +kernel
theorem block1 : table 16 16 = true := by decide +kernel
theorem block2 : table 32 16 = true := by decide +kernel
theorem block3 : table 48 16 = true := by decide +kernel

theorem bounded {i : Nat} (small : i < 64) : KeyProof i := by
  apply key
  by_cases b0 : i < 16
  · exact certified block0 (Nat.zero_le _) b0
  by_cases b1 : i < 32
  · exact certified block1 (Nat.le_of_not_lt b0) b1
  by_cases b2 : i < 48
  · exact certified block2 (Nat.le_of_not_lt b1) b2
  exact certified block3 (Nat.le_of_not_lt b2) small

end JsProof.Test262.TypedIndices
