import Test262BufferCopyMake

/-!
Dense source writes, preserving Uint8 conversion and byte-order semantics. Both comparison strategies quantify over every valid index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferCopy
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews

def patternAt (k : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (k+1) :: patternAt (k+1) n

theorem pattern_length (k n : Nat) : (patternAt k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [patternAt,List.length_cons,ih]

theorem pattern_entry {i n : Nat} (k : Nat) (inside : i < n) :
    entry (patternAt k n) i = some (k+i+1) := by
  induction n generalizing k i with
  | zero => exact False.elim (Nat.not_lt_zero _ inside)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [patternAt,entry,ih (k+1) (Nat.lt_of_succ_lt_succ inside),Nat.succ_add]
      rfl

theorem paint_complete (id k : Nat) (h : Bytes) {n : Nat} (small : k+n ≤ 255) :
    ∃ t, paint id k (patternAt k n) h = some t := by
  induction n generalizing k h with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [Nat.add_succ,← Nat.succ_add] at small
    have bound : k+1 < 256 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ n) small)
    let next := (lane id k true).write (k+1) h
    have store : write id k (k+1) h = some next := by
      rw [write,(BufferMove.encoded bound).1]
    obtain ⟨t,w⟩ := ih (k+1) next small
    exact ⟨t,by rw [patternAt,paint,store]; exact w⟩

theorem painted_byte {n id i h t le} (painted : Painted id le 0 (patternAt 0 n) h t)
    (small : n ≤ 255) (inside : i < n) :
    peek id t le i = sizeValue (i+1) := by
  have item := pattern_entry 0 inside
  rw [Nat.zero_add] at item
  obtain ⟨word,enc,read⟩ := painted.at_offset item
  obtain ⟨enc',dec⟩ := BufferMove.encoded (Nat.lt_succ_of_le (Nat.le_trans inside small))
  rw [enc'] at enc
  cases enc
  rw [Nat.zero_add] at read
  rw [peek,read,dec]

end JsProof.Test262.BufferCopy
