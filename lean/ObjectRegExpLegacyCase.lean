import ObjectStringCase
import ObjectRegExpCaseClass

/-! ECMAScript 2025 §22.2.2.7.3. Legacy /i uppercases one code
unit, preserving the original on expansion or a non-ASCII to ASCII
transition. Unicode /iu instead consults simple and common folds.
The script reader restricts input to units below U+A000, disjoint
from surrogates and from Unicode 17 uppercase additions. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLegacyCase
open Values (Text)
open Strings.Casing (Transformed transform transform_iff)
open RegExpSimple (Edition fold)

def old (c : Nat) : Text → Nat
  | [u] => if 128 ≤ c ∧ u < 128 then c else u
  | _ => c

def legacy (c : Nat) := old c (transform .upper [c])

inductive Converted (c : Nat) : Nat → Prop where
  | wide : Transformed .upper [c] xs → xs.length ≠ 1 → Converted c c
  | restricted : Transformed .upper [c] [u] → 128 ≤ c → u < 128 → Converted c c
  | one : Transformed .upper [c] [u] → ¬(128 ≤ c ∧ u < 128) → Converted c u

theorem converted_iff : legacy c = u ↔ Converted c u := by
  constructor
  · intro eq
    subst u
    unfold legacy
    cases made : transform .upper [c] with
    | nil => exact .wide (transform_iff.mp made) (by decide)
    | cons x xs =>
      cases xs with
      | nil =>
        rw [old]
        split
        next yes => exact .restricted (transform_iff.mp made) yes.1 yes.2
        next no => exact .one (transform_iff.mp made) no
      | cons y ys => exact .wide (transform_iff.mp made) (fun eq => by cases eq)
  · intro ran
    unfold legacy
    cases ran with
    | @wide xs h ne =>
      rw [transform_iff.mpr h]
      cases xs with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => exact False.elim (ne rfl)
        | cons => rfl
    | restricted h hi lo => rw [transform_iff.mpr h,old,ite_eq_left ⟨hi,lo⟩]
    | one h no => rw [transform_iff.mpr h,old,ite_eq_right no]

structure Mode where
  unicode : Bool
  ignoreCase : Bool
  deriving Lean.ToExpr

def canon (e : Edition) (m : Mode) (c : Nat) :=
  if !m.ignoreCase then c else if m.unicode then fold e c else legacy c

def Canonicalized (e : Edition) (m : Mode) (c u : Nat) : Prop :=
  if !m.ignoreCase then c = u
  else if m.unicode then Strings.Casing.Maps (RegExpSimple.table e) c [u]
  else Converted c u

theorem canonicalized_iff : canon e m c = u ↔ Canonicalized e m c u := by
  unfold canon Canonicalized
  split
  · exact Iff.rfl
  · split
    · exact RegExpSimple.fold_iff
    · exact converted_iff

def accepts (e : Edition) (m : Mode) (p n : Nat) :=
  decide (canon e m n = canon e m p)

theorem accepts_iff : accepts e m p n = true ↔
    ∃ u, Canonicalized e m p u ∧ Canonicalized e m n u := by
  constructor
  · intro eq
    exact ⟨_,canonicalized_iff.mp rfl,canonicalized_iff.mp (of_decide_eq_true eq)⟩
  · rintro ⟨u,a,b⟩
    exact decide_eq_true ((canonicalized_iff.mpr b).trans (canonicalized_iff.mpr a).symm)

theorem sharp_s : legacy 0xdf = 0xdf ∧ legacy 0x1e9e = 0x1e9e ∧
    fold .v16 0x1e9e = 0xdf ∧ fold .v17 0x1e9e = 0xdf := ⟨rfl,rfl,rfl,rfl⟩

theorem long_s : legacy 0x17f = 0x17f ∧ legacy 115 = 83 ∧
    fold .v16 0x17f = 115 ∧ fold .v17 0x17f = 115 := ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Objects.RegExpLegacyCase
