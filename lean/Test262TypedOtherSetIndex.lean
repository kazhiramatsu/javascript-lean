import Test262TypedOtherSetRoute

/-!
Route the four source expression values through ToPropertyKey and back
through CanonicalNumericIndexString. A fraction, a negative number and
a nonnegative index past the end are distinct causes of a target miss.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 900000

inductive Index where
  | zero | one | fraction | negative
  deriving Repr, DecidableEq, Lean.ToExpr

def Index.number : Index → Number
  | .zero => .ofNat 0
  | .one => .ofNat 1
  | .fraction => (Decimal.ofParts false 15 (-1)).getD .nan
  | .negative => .ofInt (-1)

def Index.spelling : Index → Text
  | .zero => [48]
  | .one => [49]
  | .fraction => [49,46,53]
  | .negative => [45,49]

def Index.key (x : Index) := Key.string x.spelling

def Index.hit (size : Nat) : Index → Option Nat
  | .zero => if 0 < size then some 0 else none
  | .one => if 1 < size then some 1 else none
  | _ => none

theorem Index.routed (x : Index) :
    NumberText.render x.number = some x.spelling ∧
      Classified x.key (.numeric x.number) := by
  rw [← TypedArrayIndex.classified_iff]
  cases x <;> decide +kernel

theorem Index.found {a : Snapshot} {size : Nat} (length : a.record.length = some size)
    (x : Index) (i : Nat) : Valid a.record x.number i ↔ x.hit size = some i := by
  have iff : Valid a.record x.number i ↔
      ByteConversions.integer (.number x.number) = some (Int.ofNat i) ∧
      x.number ≠ .negZero ∧ i < size := by
    constructor
    · intro valid
      obtain ⟨_,sizeEq,small⟩ := valid.bound
      cases Option.some.inj (sizeEq.symm.trans length)
      exact ⟨ByteConversions.integer_iff.mpr valid.exact,valid.sign,small⟩
    · rintro ⟨exact,sign,inside⟩
      exact ⟨ByteConversions.integer_iff.mp exact,sign,_,length,inside⟩
  rw [iff]
  cases x with
  | zero =>
    have cast : ByteConversions.integer (.number Index.zero.number) = some (.ofNat 0) :=
      by decide +kernel
    rw [cast,Index.hit]
    split
    next high =>
        constructor
        · rintro ⟨eq,_,_⟩;cases eq;rfl
        · intro eq;cases eq;exact ⟨rfl,by decide +kernel,high⟩
    next low =>
        constructor
        · rintro ⟨eq,_,lt⟩;cases eq;exact False.elim (low lt)
        · intro eq;cases eq
  | one =>
    have cast : ByteConversions.integer (.number Index.one.number) = some (.ofNat 1) :=
      by decide +kernel
    rw [cast,Index.hit]
    split
    next high =>
        constructor
        · rintro ⟨eq,_,_⟩;cases eq;rfl
        · intro eq;cases eq;exact ⟨rfl,by decide +kernel,high⟩
    next low =>
        constructor
        · rintro ⟨eq,_,lt⟩;cases eq;exact False.elim (low lt)
        · intro eq;cases eq
  | fraction =>
    have cast : ByteConversions.integer (.number Index.fraction.number) = none :=
      by decide +kernel
    rw [cast]
    exact ⟨(fun bad => by cases bad.1),(fun bad => by cases bad)⟩
  | negative =>
    have cast : ByteConversions.integer (.number Index.negative.number) = some (-1) :=
      by decide +kernel
    rw [cast]
    exact ⟨(fun bad => by cases bad.1),(fun bad => by cases bad)⟩

theorem Index.descriptor {a : Snapshot} {size : Nat} (length : a.record.length = some size)
    (x : Index) : a.descriptor x.number =
      (x.hit size).map (fun i => .fresh (a.value i)) := by
  cases hit : x.hit size with
  | none =>
    refine TypedArrayIndex.absent_iff.mpr (fun i present => ?_)
    have h := (x.found length i).mp present
    rw [hit] at h;cases h
  | some i => exact TypedArrayIndex.descriptor_iff.mpr ⟨i,(x.found length i).mpr hit,rfl⟩
end JsProof.Test262.TypedOtherSet
