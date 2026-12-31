import ObjectIntlNamedZoneLookup

/-!
Folding only affects ASCII code points. Both ASCII casing operations
preserve the selected record. At a JS call site using ordinary Unicode
String methods the input must be ASCII before using this specialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

def uppercase (s : Text) := s.map Canonical.upper

theorem lower_lower (n : Nat) :
    Language.lower (Language.lower n) = Language.lower n := by
  unfold Language.lower
  by_cases fits : 65 ≤ n ∧ n ≤ 90
  · have high : 90 < n+32 := Nat.lt_of_lt_of_le (show 90 < 65+32 by decide)
      (Nat.add_le_add_right fits.1 32)
    have no : ¬ (65 ≤ n+32 ∧ n+32 ≤ 90) := fun h => Nat.not_le.mpr high h.2
    rw [ite_eq_left fits,ite_eq_right no]
  · rw [ite_eq_right fits,ite_eq_right fits]

theorem lower_upper (n : Nat) :
    Language.lower (Canonical.upper n) = Language.lower n := by
  unfold Canonical.upper
  split
  · next fits =>
    have low : 65 ≤ n-32 := Nat.sub_le_sub_right fits.1 32
    have high : n-32 ≤ 90 := Nat.sub_le_sub_right fits.2 32
    have no : ¬ (65 ≤ n ∧ n ≤ 90) := fun h =>
      Nat.not_le.mpr (Nat.lt_of_lt_of_le (show 90 < 97 by decide) fits.1) h.2
    rw [Language.lower,Language.lower,ite_eq_left ⟨low,high⟩,ite_eq_right no,
      Nat.sub_add_cancel (Nat.le_trans (show 32 ≤ 97 by decide) fits.1)]
  · rfl

theorem twice (s) : fold (fold s) = fold s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    change _ :: fold (fold xs) = _ :: fold xs
    rw [ih,lower_lower]

theorem caps (s) : fold (uppercase s) = fold s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    change _ :: fold (uppercase xs) = _ :: fold xs
    rw [ih,lower_upper]

theorem caseIndependent (s zs) :
    locate (fold s) zs = locate s zs ∧ locate (uppercase s) zs = locate s zs :=
  ⟨same (twice s) zs,same (caps s) zs⟩

theorem names {xs} (cat : Zones xs) {z} (hit : z ∈ cat.records) :
    select .identifier z.name cat.records = some z.name ∧
    select .identifier (uppercase z.name) cat.records = some z.name ∧
    select .identifier (fold z.name) cat.records = some z.name :=
  ⟨found hit rfl _,found hit (caps z.name) _,found hit (twice z.name) _⟩

theorem primaryNames {xs} (cat : Zones xs) {x} (hit : x ∈ xs) :
    select .identifier x cat.records = some x ∧
    select .identifier (uppercase x) cat.records = some x ∧
    select .identifier (fold x) cat.records = some x :=
  names cat (cat.published x hit)

end JsProof.Objects.Intl.NamedZone
