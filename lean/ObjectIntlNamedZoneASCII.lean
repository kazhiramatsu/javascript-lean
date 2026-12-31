import ObjectIntlNamedZoneCase
import ObjectStringCase

/-!
All ASCII inputs are checked against the shared Unicode data. The
induction proves the ordinary String casing relation for inputs of
arbitrary length, including non-letter characters used in zone names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

open Strings.Casing (Direction Transformed Converted Decoded point_iff)

def change : Direction → Nat → Nat
  | .upper => Canonical.upper
  | .lower => Language.lower

def test (d : Direction) (c : Nat) :=
  decide (d.table.read c = [change d c]) &&
  decide (Text.encode (change d c) = [change d c])

def checkTo (d : Direction) : Nat → Bool
  | 0 => true
  | n+1 => test d n && checkTo d n

def checked (d) := checkTo d 128

theorem atIndex {d n c} (ready : checkTo d n = true) (lt : c < n) : test d c = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero c lt)
  | succ n ih =>
    rw [checkTo,Bool.and_eq_true] at ready
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with small|eq
    · exact ih ready.2 small
    · rw [eq];exact ready.1

theorem lower : checked .lower = true := by kernel_rfl
theorem upper : checked .upper = true := by kernel_rfl

theorem single {c : Nat} (small : c < 128) (d : Direction) :
    d.table.read c = [change d c] ∧ Text.encode (change d c) = [change d c] := by
  have fact : checked d = true := by cases d <;> first | exact lower | exact upper
  have ok := atIndex fact small
  rw [test,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ok

def simple (xs : Text) := xs.all (fun c => decide (c < 128))

theorem mapped {xs} (ok : simple xs = true) (d : Direction) (before) :
    Decoded xs xs ∧ Converted d before xs (xs.map (change d)) ∧
    Strings.Casing.units (xs.map (change d)) = xs.map (change d) := by
  induction xs generalizing before with
  | nil => exact ⟨.done,.done,rfl⟩
  | cons x xs ih =>
    rw [simple,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨read,encode⟩ := single ok.1 d
    obtain ⟨raw,tail,units⟩ := ih ok.2 (x::before)
    have no : ¬ Strings.Casing.special d before x xs = true := by
      intro yes
      have pos := (Strings.Casing.special_iff.mp yes).2.1
      have small := ok.1
      rw [pos] at small
      exact (by decide : ¬ (0x3A3 < 128)) small
    refine ⟨.single ?_ raw,?_,?_⟩
    · intro _ _ _ pair
      exact Nat.not_le.mpr (Nat.lt_trans ok.1 (by decide : 128 < 0xD800)) pair.1
    · have letter : Strings.Casing.point d before x xs = [change d x] := by
        rw [Strings.Casing.point,ite_eq_right no,read]
      exact Converted.next (point_iff.mp letter) tail
    · rw [List.map_cons,Strings.Casing.units,encode,units];rfl

theorem converted {s} (ok : simple s = true) (d : Direction) :
    Transformed d s (s.map (change d)) :=
  let h := mapped ok d []
  ⟨_,_,h.1,h.2.1,h.2.2.symm⟩

end JsProof.Objects.Intl.NamedZone
