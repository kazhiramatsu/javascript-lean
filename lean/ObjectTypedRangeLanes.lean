import ObjectTypedRangeLimit

/-!
A single arbitrary element can be queried without materializing
a byte buffer. Its entire encoded word is preserved, including arbitrary
NaN payloads and the signs of zero, for either byte ordering.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Ranges
open Values

open DataViews (Bytes Span pack_congr)
open Transfer (Octets octets Moved position lane)
open ArrayRange (Copy)

variable {v : View} {c : Copy} {h t : Bytes} {n i : Nat}

theorem Placed.word {src dst : Octets} (run : Placed src dst h 0 n t)
    (le : Bool) {offset width : Nat} (fits : offset+width ≤ n) :
    DataViews.pack (t dst.block) le (dst.start+offset) width =
      DataViews.pack (h src.block) le (src.start+offset) width := by
  induction width generalizing offset with
  | zero => rfl
  | succ w ih =>
    have inside : offset < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) fits
    have hit : offset < 0+n := by rw [Nat.zero_add];exact inside
    have byte : t dst.block (dst.start+offset) = h src.block (src.start+offset) :=
      run.inside offset (Nat.zero_le _) hit
    have later : offset+1+w ≤ n := by
      rw [Nat.add_assoc,Nat.add_comm 1 w]
      exact fits
    rw [DataViews.pack,DataViews.pack,byte,Nat.add_assoc dst.start,
      Nat.add_assoc src.start,ih later]

abbrev Changed (v : View) (c : Copy) (h : Bytes) (n : Nat) (t : Bytes) :=
  Placed (position v c.source) (position v c.target) h 0 (n*v.element.bytes) t

theorem replaced (run : Changed v c h n t) (le : Bool) (hit : i < n) :
    (lane v le (c.target+i)).read t = (lane v le (c.source+i)).read h := by
  have fit : i*v.element.bytes + v.element.bytes ≤ n*v.element.bytes := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hit
  have same := run.word le fit
  unfold lane Span.read
  dsimp only
  rw [Nat.add_mul,Nat.add_mul,← Nat.add_assoc,← Nat.add_assoc]
  exact same

theorem retained (run : Changed v c h n t) (le : Bool) (outside : i < c.target ∨ c.target+n ≤ i) :
    (lane v le i).read t = (lane v le i).read h := by
  unfold lane Span.read
  dsimp only
  apply pack_congr
  intro j inside
  apply run.outside
  right
  rw [Nat.zero_add]
  change v.offset + i*v.element.bytes + j < v.offset + c.target*v.element.bytes ∨
    v.offset + c.target*v.element.bytes + n*v.element.bytes ≤ v.offset + i*v.element.bytes + j
  cases outside with
  | inl before =>
    left
    rw [Nat.add_assoc]
    apply Nat.add_lt_add_left
    have bound := Nat.mul_le_mul_right v.element.bytes before
    rw [Nat.succ_mul] at bound
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) bound
  | inr later =>
    right
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ later) _) (Nat.le_add_right _ _)

def original (c : Copy) (n i : Nat) :=
  if c.target ≤ i ∧ i < c.target+n then c.source + (i-c.target) else i

theorem read_original (run : Changed v c h n t) (le : Bool) (i : Nat) :
    (lane v le i).read t = (lane v le (original c n i)).read h := by
  unfold original
  split
  · next hit =>
    obtain ⟨low,high⟩ := hit
    have inside : i-c.target < n := by
      refine Nat.lt_of_add_lt_add_left (show c.target + (i-c.target) < c.target + n from ?_)
      rw [Nat.add_sub_of_le low]
      exact high
    have same := replaced run le inside
    rw [Nat.add_sub_of_le low] at same
    exact same
  · next miss =>
    apply retained run
    cases Nat.lt_or_ge i c.target with
    | inl lt => exact .inl lt
    | inr ge => exact .inr (Nat.le_of_not_lt fun lt => miss ⟨ge,lt⟩)

theorem copy_read (v : View) (c : Copy) (len : Nat) (h : Bytes) (le : Bool) (i : Nat) :
    (lane v le i).read (copy v c len h) =
      (lane v le (original c (live c len) i)).read h :=
  read_original (copy_placed v c len h) le i

theorem copy_separate (v : View) (c : Copy) (len : Nat) (h : Bytes)
    {id : ObjectId} (different : id ≠ v.buffer) (i : Nat) :
    copy v c len h id i = h id i :=
  (copy_placed v c len h).outside id i (.inl different)

end JsProof.Objects.TypedArrays.Ranges
