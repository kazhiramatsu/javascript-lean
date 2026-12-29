import ObjectTypedTransferClone
import ObjectArrayRangePlan

/-!
ECMA-262 2025 §23.2.3.6, steps 17.12–14. A byte copy reads
from the current store, including in the presence of aliases. When
an overlapping write could change a future read, the loop traverses
the interval from high to low. Other agents do not write the block.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Ranges
open Values

open DataViews (Bytes Span pack_congr)
open Transfer (Octets octets Moved position lane)
open ArrayRange (Copy)

def step (src dst : Octets) (h : Bytes) (i : Nat) :=
  dst.store h i (src.cell h i)

def ascending (src dst : Octets) (h : Bytes) : Nat → Bytes
  | 0 => h
  | n+1 => step src dst (ascending src dst h n) n

def descending (src dst : Octets) (h : Bytes) : Nat → Nat → Bytes
  | 0, _ => h
  | n+1, lo => step src dst (descending src dst h n (lo+1)) lo

/-- Index interval [lo, lo+n) relative to the two starts. -/
structure Placed (src dst : Octets) (h : Bytes) (lo n : Nat) (t : Bytes) : Prop where
  inside : ∀ i, lo ≤ i → i < lo+n → dst.cell t i = src.cell h i
  outside : ∀ b p, b ≠ dst.block ∨ p < dst.start+lo ∨ dst.start+(lo+n) ≤ p →
    t b p = h b p

variable {src dst : Octets} {h t : Bytes} {n len lo i : Nat}

theorem ascending_ok (safe : dst.start ≤ src.start ∨ src.start+len ≤ dst.start)
    (within : n ≤ len) : Moved src dst h n (ascending src dst h n) := by
  induction n with
  | zero => exact .done
  | succ j ih =>
    have before := ih (Nat.le_trans (Nat.le_succ _) within)
    refine Moved.next before ?_
    rw [before.next_read]
    symm
    apply before.outside
    right
    cases safe with
    | inl down => exact .inr (Nat.add_le_add_right down _)
    | inr after => exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left within _) after)

theorem descending_ok (up : src.start < dst.start) :
    Placed src dst h lo n (descending src dst h n lo) := by
  induction n generalizing lo with
  | zero =>
    exact ⟨fun _ ge lt => (Nat.not_lt_of_ge ge lt).elim,fun _ _ _ => rfl⟩
  | succ j ih =>
    have earlier := ih (lo := lo+1)
    have hi : lo+1+j = lo+(j+1) := by rw [Nat.add_assoc,Nat.add_comm 1]
    constructor
    · intro p ge lt
      unfold descending step
      cases Nat.eq_or_lt_of_le ge with
      | inl same =>
        subst p
        rw [Octets.cell,Octets.store,ite_eq_left ⟨rfl,rfl⟩]
        apply earlier.outside
        exact .inr (.inl (Nat.lt_trans (Nat.add_lt_add_right up lo)
          (Nat.add_lt_add_left (Nat.lt_succ_self lo) dst.start)))
      | inr more =>
        have diff : dst.start+p ≠ dst.start+lo := Nat.ne_of_gt (Nat.add_lt_add_left more _)
        rw [Octets.cell,Octets.store,ite_eq_right (fun e => diff e.2)]
        exact earlier.inside p more (hi.symm ▸ lt)
    · intro b p away
      have skip : ¬(b = dst.block ∧ p = dst.start+lo) := by
        rintro ⟨rfl,rfl⟩
        rcases away with a|a|a
        · exact a rfl
        · exact Nat.lt_irrefl _ a
        · exact Nat.not_lt_of_ge a
            (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos j)) _)
      rw [descending,step,Octets.store,ite_eq_right skip]
      apply earlier.outside
      rcases away with a|a|a
      · exact .inl a
      · exact .inr (.inl (Nat.lt_trans a (Nat.add_lt_add_left (Nat.lt_succ_self lo) _)))
      · rw [hi]
        exact .inr (.inr a)

def backward (src dst : Octets) (len : Nat) :=
  decide (src.start < dst.start ∧ dst.start < src.start+len)

/-- The requested length selects the direction even if a resize
during argument conversion reduces the number of live bytes. -/
def move (src dst : Octets) (len n : Nat) (h : Bytes) :=
  if backward src dst len then descending src dst h n 0 else ascending src dst h n

theorem placement (within : n ≤ len) : Placed src dst h 0 n (move src dst len n h) := by
  unfold move
  split
  · next yes => exact descending_ok (of_decide_eq_true yes).1
  · next no =>
    have safe : dst.start ≤ src.start ∨ src.start+len ≤ dst.start := by
      cases Nat.lt_or_ge src.start dst.start with
      | inr ok => exact .inl ok
      | inl lt => exact .inr (Nat.le_of_not_lt fun over => no (decide_eq_true ⟨lt,over⟩))
    have moved := ascending_ok (h := h) safe within
    constructor
    · intro p _ hit
      rw [Nat.zero_add] at hit
      exact moved.inside hit
    · intro b p outside
      rw [Nat.zero_add] at outside
      exact moved.outside outside

end JsProof.Objects.TypedArrays.Ranges
