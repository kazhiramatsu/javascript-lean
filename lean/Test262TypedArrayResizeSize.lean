import Test262TypedArrayResizeSyntax
import ObjectDataViewIndex

/-! ECMA-262 §§10.4.5, 23.2.5.1.3 and 25.1.6.6. The view's
fixed geometry is stable. The witnessed length of the buffer changes.
Each multiplier and subtraction is an exact bounded integer. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArraySetup

def Setup.valid (s : Setup) : Bool :=
  decide (s.offset + s.count ≤ s.initial ∧ s.initial ≤ s.maximum ∧ s.maximum ≤ 64)

def Setup.layout (s : Setup) (k : Element) : Layout :=
  ⟨k,s.offset * k.bytes,some s.count⟩

def Setup.extent (s : Setup) (k : Element) : Extent :=
  ⟨s.initial * k.bytes,s.maximum * k.bytes⟩

def Setup.endByte (s : Setup) (k : Element) := (s.offset + s.count) * k.bytes

theorem geometry (s : Setup) (k : Element) (n : Nat) :
    (s.layout k).view.Fits n ↔ s.endByte k ≤ n := by
  rw [fixed_iff (count := s.count) rfl,Setup.endByte,Nat.add_mul];exact Iff.rfl

theorem out_iff (s : Setup) (k : Element) (n : Nat) :
    Invalid (s.layout k) (.live n) ↔ n < s.endByte k := by
  rw [← Nat.not_le,← geometry,← live_iff (i := targetId)]
  change ((s.layout k).record (.live n)).outOfBounds = true ↔
    ¬ ((s.layout k).record (.live n)).outOfBounds = false
  cases ((s.layout k).record (.live n)).outOfBounds <;> decide

theorem frontier (s : Setup) (k : Element) (positive : 0 < s.offset + s.count) :
    (s.layout k).view.Fits (s.endByte k) ∧
    Invalid (s.layout k) (.live (s.endByte k - 1)) := by
  refine ⟨(geometry ..).mpr (Nat.le_refl _),(out_iff ..).mpr ?_⟩
  exact Nat.sub_lt (Nat.mul_pos positive k.positive) (by decide)

theorem valid_setup {s : Setup} (ok : s.valid = true) (k : Element) :
    let b := s.extent k
    let l := s.layout k
    l.offset % k.bytes = 0 ∧ b.bytes ≤ b.limit ∧ b.limit ≤ 512 ∧
    validate (l.store (.live b.bytes)).slots (l.store (.live b.bytes)).load target =
      .normal (l.record (.live b.bytes)) := by
  obtain ⟨fits,inside,bounded⟩ := of_decide_eq_true ok
  have width : k.bytes ≤ 8 := by cases k <;> decide
  exact ⟨Nat.mul_mod_left _ _,Nat.mul_le_mul_right _ inside,Nat.mul_le_mul bounded width,
    live ((geometry ..).mpr (Nat.mul_le_mul_right _ fits))⟩

def Size.valid (s : Size) := decide (s.units ≤ 64 ∧ s.subtract ≤ 4096)

def Size.raw (s : Size) (k : Element) : Nat := k.bytes * s.units

def Size.numeric (s : Size) (k : Element) : Values.Number :=
  if s.subtract ≤ s.raw k then Values.Number.ofNat (s.raw k - s.subtract)
  else Values.Number.ofInt (.negSucc ((s.subtract - s.raw k) - 1))

def Size.index (s : Size) (k : Element) : Except DataViews.Error Nat :=
  if s.subtract ≤ s.raw k then .ok (s.raw k - s.subtract) else .error .rangeError

theorem exact_index {s : Size} (valid : s.valid = true) (k : Element) :
    DataViews.toIndex (s.numeric k) = s.index k := by
  obtain ⟨small,short⟩ := of_decide_eq_true valid
  have width : k.bytes ≤ 8 := by cases k <;> decide
  have cap : s.raw k ≤ 512 := Nat.mul_le_mul width small
  rw [Size.numeric,Size.index]
  split
  · exact DataViews.index_natural (Nat.le_trans (Nat.sub_le ..) (Nat.le_trans cap (by decide)))
  · rename_i neg
    have pos := Nat.sub_pos_of_lt (Nat.lt_of_not_ge neg)
    apply DataViews.index_negative
    rw [Nat.sub_add_cancel pos]
    exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans short (by decide))

-- The host returns unhandled. Failure to allocate a permitted resize
-- throws before the backing block or length is changed. Invalid indices
-- and excessive lengths also enter the catch block, without a write.
def resize (b : Extent) (k : Element) (req : Size) (resources : Bool) : Bool × Extent :=
  match req.index k with
  | .error _ => (false,b)
  | .ok n => b.resize n resources

theorem refused {b : Extent} {k : Element} {req : Size} {resources : Bool}
    (failed : (resize b k req resources).1 = false) :
    (resize b k req resources).2 = b := by
  rw [resize] at failed ⊢
  cases idx : req.index k with
  | error _ => rfl
  | ok n => rw [idx] at failed;exact (b.changed n resources).2.1 failed

theorem permitted {b : Extent} {k : Element} {req : Size} {resources : Bool}
    (success : (resize b k req resources).1 = true) :
    resources = true ∧ ∃ n, req.index k = .ok n ∧ n ≤ b.limit ∧
      (resize b k req resources).2 = ⟨n,b.limit⟩ := by
  rw [resize] at success ⊢
  cases idx : req.index k with
  | error _ => rw [idx] at success;cases success
  | ok n =>
    rw [idx] at success
    obtain ⟨enough,allowed⟩ := (b.changed n resources).1.mp success
    refine ⟨enough,n,rfl,allowed,?_⟩
    change (b.resize n resources).2 = _
    rw [Extent.resize,enough,decide_eq_true allowed];rfl

end JsProof.Test262.TypedArrayResize
