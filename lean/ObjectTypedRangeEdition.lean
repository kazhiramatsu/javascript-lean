import ObjectTypedRangeLanes

/-!
%TypedArray%.prototype.copyWithin. Compare ECMA-262 2025 §23.2.3.6
step 17.14 with ECMA-262 2026 §23.2.3.6 step 17.7. In 2025 the
first inaccessible byte ends the copy. A backward walk therefore
can stop before writing any bytes. In 2026 the refreshed lengths
clip the count before the overlap test. The proofs below are for
a single-agent buffer with no intervening calls during the byte loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.TypedArrays.Ranges
open DataViews (Bytes)
open Transfer (position Octets lane)
open ArrayRange (Copy)

def descendingFirst (v : View) (c : Copy) :=
  backward (position v c.source) (position v c.target) (c.count*v.element.bytes)

def lastByte (v : View) (c : Copy) := c.count*v.element.bytes - 1

def lastAccessible (v : View) (c : Copy) (n : Nat) :=
  let i := lastByte v c
  decide (i < c.count*v.element.bytes ∧ (position v c.source).start+i < limit v n ∧
      (position v c.target).start+i < limit v n)

theorem activeLast {v : View} {c : Copy} {n : Nat} :
    lastAccessible v c n = true ↔ active v c n (lastByte v c) :=
  decide_eq_true_iff

/-- In 2025 ascending copies can touch exactly the accessible prefix.
For descending order, the first inspected byte is the final byte of
the requested range. If it is accessible all lower indices are too. -/
def copy25 (v : View) (c : Copy) (n : Nat) (h : Bytes) :=
  if descendingFirst v c then
    if lastAccessible v c n then descending (position v c.source) (position v c.target)
      h (c.count*v.element.bytes) 0 else h
  else ascending (position v c.source) (position v c.target) h (live c n*v.element.bytes)

def copy26 (v : View) (c : Copy) (n : Nat) (h : Bytes) :=
  let total := live c n*v.element.bytes
  move (position v c.source) (position v c.target) total total h

variable {v : View} {c : Copy} {n : Nat} {h : Bytes}

theorem last_iff (positive : 0 < c.count) :
    lastAccessible v c n = true ↔ live c n = c.count := by
  have width := v.element.positive
  have bytes := Nat.mul_pos positive width
  rw [activeLast,← live_iff,lastByte]
  have clipped := Nat.mul_le_mul_right v.element.bytes (show live c n ≤ c.count from Nat.min_le_left _ _)
  constructor
  · intro inside
    apply Nat.eq_of_mul_eq_mul_right width
    exact Nat.le_antisymm clipped (by
      rw [← Nat.sub_add_cancel bytes]
      exact inside)
  · intro full
    rw [full]
    exact Nat.sub_lt bytes (by decide)

theorem ascending25 (forward : descendingFirst v c = false) :
    copy25 v c n h = copy v c n h := by
  rw [copy25,forward,copy,move]
  unfold descendingFirst at forward
  rw [forward]
  rfl

theorem truncation25 (reverse : descendingFirst v c = true) (short : live c n < c.count) :
    ¬ active v c n (lastByte v c) ∧ copy25 v c n h = h := by
  have stop : lastAccessible v c n ≠ true :=
    fun yes => Nat.ne_of_lt short ((last_iff (Nat.lt_of_le_of_lt (Nat.zero_le _) short)).mp yes)
  exact ⟨fun yes => stop (activeLast.mpr yes),by rw [copy25,ite_eq_left reverse,ite_eq_right stop]⟩

theorem full25 (unchanged : live c n = c.count) : copy25 v c n h = copy v c n h := by
  cases reverse : descendingFirst v c with
  | false => exact ascending25 reverse
  | true =>
    have pos : 0 < c.count := by
      apply Nat.pos_of_ne_zero
      intro count
      unfold descendingFirst backward at reverse
      rw [count,Nat.zero_mul,Nat.add_zero] at reverse
      have contradiction := of_decide_eq_true reverse
      exact Nat.lt_asymm contradiction.1 contradiction.2
    rw [copy25,ite_eq_left reverse,ite_eq_left ((last_iff pos).mpr unchanged),copy,move]
    unfold descendingFirst at reverse
    rw [ite_eq_left reverse,unchanged]

theorem placed26 (v : View) (c : Copy) (n : Nat) (h : Bytes) :
    Changed v c h (live c n) (copy26 v c n h) :=
  placement (Nat.le_refl _)

theorem sameDirection (v : View) (c : Copy) (n : Nat) (h : Bytes)
    (stable : live c n = c.count) : copy26 v c n h = copy v c n h := by
  rw [copy26,copy,stable]

theorem editions (v : View) (c : Copy) (n : Nat) (h : Bytes)
    (stable : live c n = c.count) : copy25 v c n h = copy26 v c n h :=
  (full25 stable).trans (sameDirection v c n h stable).symm

theorem placed_unique {src dst : Octets} {s t : Bytes}
    (a : Placed src dst h 0 n s) (b : Placed src dst h 0 n t) (id pos : Nat) :
    s id pos = t id pos := by
  by_cases on : id = dst.block ∧ dst.start ≤ pos ∧ pos < dst.start+n
  · obtain ⟨rfl,lo,hi⟩ := on
    have atIndex : pos-dst.start < 0+n := by
      rw [Nat.zero_add]
      apply Nat.lt_of_add_lt_add_left
      rw [Nat.add_sub_of_le lo]
      exact hi
    have same := (a.inside _ (Nat.zero_le _) atIndex).trans
      (b.inside _ (Nat.zero_le _) atIndex).symm
    unfold Octets.cell at same
    rw [Nat.add_sub_of_le lo] at same
    exact same
  · have outside : id ≠ dst.block ∨ pos < dst.start + 0 ∨ dst.start+(0+n) ≤ pos := by
      rw [Nat.zero_add]
      by_cases same : id = dst.block
      · cases Nat.lt_or_ge pos dst.start with
        | inl lt => exact .inr (.inl lt)
        | inr lo => exact .inr (.inr (Nat.le_of_not_lt fun hi => on ⟨same,lo,hi⟩))
      · exact .inl same
    exact (a.outside _ _ outside).trans (b.outside _ _ outside).symm

theorem agrees26 (v : View) (c : Copy) (n : Nat) (h : Bytes) (id pos : Nat) :
    copy26 v c n h id pos = copy v c n h id pos :=
  placed_unique (placed26 ..) (copy_placed ..) id pos

end JsProof.Objects.TypedArrays.Ranges
