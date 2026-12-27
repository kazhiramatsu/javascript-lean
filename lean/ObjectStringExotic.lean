import ObjectArrayIndex

/-!
ECMA-262 (2025) §§7.1.21 and 10.4.3.5. For a String of length at
most 2^32-1 the only possible hits are canonical nonnegative decimal
keys below that limit. Require an exact decimal round trip. There is
no conversion to Int32, no normalization of "-0" and no host printer.
-/
set_option backward.match.sparseCases false

namespace JsProof.Objects.StringIndex
open Values
open Assign (indexKey lengthKey stringEntries)
open Arrays (maxLength)

def index (k : Key) : Option Nat :=
  match k.arrayIndex with
  | some i => if k = indexKey i then some i else none
  | none => none

theorem index_of {i : Nat} (small : i < maxLength) : index (indexKey i) = some i := by
  rw [index,Arrays.indexKey_parses small]
  exact ite_eq_left (Eq.refl (indexKey i))

theorem index_iff {k : Key} {i : Nat} :
    index k = some i ↔ i < maxLength ∧ k = indexKey i := by
  constructor
  · intro ok
    unfold index at ok
    cases parsed : k.arrayIndex with
    | none => rw [parsed] at ok; cases ok
    | some n =>
      rw [parsed] at ok
      change (if k = indexKey n then some n else none) = some i at ok
      split at ok
      next eq => cases ok;exact ⟨Arrays.index_bound parsed,eq⟩
      next => cases ok
  · rintro ⟨small,rfl⟩
    exact index_of small

def data (u : Nat) : Descriptor := .data (.primitive (.text [u])) false true false

def property (s : Text) (k : Key) : Option Descriptor := do
  let i ← index k
  return data (← Text.unitAt s i)

theorem property_iff {s : Text} {k : Key} {d : Descriptor} (size : s.length ≤ maxLength) :
    property s k = some d ↔
      ∃ i, ∃ h : i < s.length, k = indexKey i ∧ d = data s[i] := by
  constructor
  · intro ok
    rw [property] at ok
    cases key : index k with
    | none => rw [key] at ok; cases ok
    | some i =>
      rw [key] at ok
      change (Text.unitAt s i >>= fun u => some (data u)) = some d at ok
      by_cases h : i < s.length
      · rw [Text.unitAt_get h] at ok
        cases ok
        exact ⟨i,h,(index_iff.mp key).2,rfl⟩
      · rw [Text.unitAt,dite_eq_right h] at ok
        cases ok
  · rintro ⟨i,h,rfl,rfl⟩
    rw [property,index_of (Nat.lt_of_lt_of_le h size)]
    change (Text.unitAt s i >>= fun u => some (data u)) = _
    rw [Text.unitAt_get h]
    rfl

theorem absent {s : Text} {k : Key} (size : s.length ≤ maxLength) :
    property s k = none ↔ ∀ i, i < s.length → k ≠ indexKey i := by
  constructor
  · intro missing i h eq
    have read := (property_iff (d := data s[i]) size).mpr ⟨i,h,eq,rfl⟩
    rw [missing] at read
    cases read
  · intro missing
    cases answer : property s k with
    | none => rfl
    | some d =>
      obtain ⟨i,h,eq,_⟩ := (property_iff size).mp answer
      exact False.elim (missing i h eq)

theorem code_unit {s : Text} {k : Key} {d : Descriptor}
    (valid : Text.Valid s) (size : s.length ≤ maxLength) (ok : property s k = some d) :
    ∃ u, u < 65536 ∧ d = .data (.primitive (.text [u])) false true false := by
  obtain ⟨i,h,_,rfl⟩ := (property_iff size).mp ok
  exact ⟨_,Text.unitAt_valid valid (Text.unitAt_get h),rfl⟩

end JsProof.Objects.StringIndex
