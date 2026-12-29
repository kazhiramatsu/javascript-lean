import ObjectArrayAt
import ObjectTypedRangePrepare

/-!
TypedArray.prototype.at and the relative index in TypedArray.prototype.with.
ECMA-262 (2025) §§23.2.3.1 and 23.2.3.36. A receiver-specific length
query represents ValidateTypedArray. Computation of a negative offset
uses the original length. An out-of-bounds result for at skips Get but
still follows the conversion, including on a zero-length receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Relative
open Values

open ArraySearch (Offset)
open Outcome (after Then then_iff)
open ArrayRange (index)

def actual (n : Nat) : Offset → Option Nat
  | .natural k => some k
  | .negative j => if j < n then some (n-(j+1)) else none
  | .negInfinity | .posInfinity => none

def within (n : Nat) (x : Offset) (len : Nat) :=
  (actual n x).bind fun k => if k < len then some k else none

theorem within_iff {n len k : Nat} {x : Offset} :
    within n x len = some k ↔ actual n x = some k ∧ k < len := by
  unfold within
  cases hit : actual n x with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | some i =>
    dsimp only [Option.bind]
    split
    · next inside =>
      constructor
      · intro eq;cases eq;exact ⟨rfl,inside⟩
      · exact fun ok => ok.1
    · next outside =>
      constructor
      · intro eq;cases eq
      · rintro ⟨eq,inside⟩
        cases eq
        exact False.elim (outside inside)

theorem frozen (n : Nat) (x : Offset) : within n x n = index n x := by
  cases x with
  | natural | negInfinity | posInfinity => rfl
  | negative j =>
    rw [within,actual,index]
    split
    · next inRange =>
      have less : n - (j+1) < n := Nat.sub_lt
        (Nat.lt_of_le_of_lt (Nat.zero_le _) inRange) (Nat.zero_lt_succ j)
      dsimp only [Option.bind]
      rw [ite_eq_left less]
    · rfl

theorem beyond (n i fresh : Nat) (outside : n ≤ i) (valid : i < fresh) :
    index n (.natural i) = none ∧ within n (.natural i) fresh = some i :=
  ⟨by rw [index,ite_eq_right (Nat.not_lt.mpr outside)],within_iff.mpr ⟨rfl,valid⟩⟩

theorem fromEnd {n len j : Nat} (inside : j < n) (lost : len ≤ n - (j+1)) :
    index n (.negative j) = some (n - (j+1)) ∧ within n (.negative j) len = none := by
  refine ⟨(ArrayRange.index_negative _ _ _).mpr ⟨inside,rfl⟩,?_⟩
  rw [within,actual,ite_eq_left inside]
  dsimp only [Option.bind]
  rw [ite_eq_right (Nat.not_lt.mpr lost)]

variable {S : Type}

def readAt (ops : ArraySearch.Ops S) (size : Option Nat) (h : Heap S)
    (id : ObjectId) (arg : Value) : Option (Outcome S Value) :=
  match size with
  | none => some (.typeError,h)
  | some n => after (ops.convert h arg) fun x t => ArrayRange.At.lookup ops t id n x

def CheckedAt (ops : ArraySearch.Ops S) (size : Option Nat) (h : Heap S)
    (id : ObjectId) (arg : Value) : Outcome S Value → Prop :=
  match size with
  | none => fun out => out = (.typeError,h)
  | some n => Then (ops.convert h arg) fun x t => ArrayRange.At.Read ops t id n x

variable {ops : ArraySearch.Ops S} {size : Option Nat} {h t : Heap S} {id : ObjectId}
  {arg : Value} {out other : Outcome S Value}

theorem read_iff : readAt ops size h id arg = some out ↔ CheckedAt ops size h id arg out := by
  cases size with
  | none => exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩
  | some => exact then_iff fun _ _ => ArrayRange.At.lookup_iff

theorem CheckedAt.unique (left : CheckedAt ops size h id arg out)
    (right : CheckedAt ops size h id arg other) : out = other :=
  Option.some.inj ((read_iff.mpr left).symm.trans (read_iff.mpr right))

theorem at_empty {x : Offset} (converted : ops.convert h arg = some (.normal x,t)) :
    readAt ops (some 0) h id arg = some (.normal .undef,t) := by
  have miss : index 0 x = none := by
    cases hit : index 0 x with
    | none => rfl
    | some i => exact False.elim (Nat.not_lt_zero i (ArrayRange.index_lt hit))
  exact read_iff.mpr (Outcome.Follows.normal converted (ArrayRange.At.Read.outside miss))

theorem at_throw {err : Value} (n : Nat) (failed : ops.convert h arg = some (.throwValue err,t)) :
    readAt ops (some n) h id arg = some (.throwValue err,t) :=
  read_iff.mpr (Outcome.Follows.thrown failed)

end JsProof.Objects.TypedArrays.Relative
