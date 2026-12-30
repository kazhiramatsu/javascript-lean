import ObjectIntlCatalogKeyword
import ObjectIntlCatalogZoneForm

/-!
Extra checks depend on the category of the original key. Literal
constraints on calendar and collation membership follow from the
corresponding published-data restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Options (ascii)

def Conditions (k : Kind) (xs : List Text) : Prop :=
  match k with
  | .calendars => ascii "gregory" ∈ xs
  | .collations => ascii "standard" ∉ xs ∧ ascii "search" ∉ xs
  | .zones => ∀ x ∈ xs, Portable x
  | _ => True

def Extra (k : Kind) (xs : List Text) : Prop :=
  match k with
  | .calendars => Checks xs ∧ supported (ascii "gregory") xs = true
  | .collations => Checks xs ∧ supported (ascii "standard") xs = false ∧
      supported (ascii "search") xs = false
  | .numerals => Checks xs
  | .currencies => Loop (fun x => currency x = true) xs
  | .units => UnitsChecked xs
  | .zones => Loop (fun x => zoneTest x = true) xs

theorem missing {x xs} (absent : x ∉ xs) : supported x xs = false := by
  cases h : supported x xs with
  | false => rfl
  | true => exact False.elim (absent (supported_iff.mp h))

theorem extra {k xs} (book : Published k xs) (facts : Conditions k xs) : Extra k xs := by
  cases k with
  | calendars => exact ⟨keyword_check book.valid,supported_iff.mpr facts⟩
  | collations =>
    change _ ∧ _ at facts
    exact ⟨keyword_check book.valid,missing facts.1,missing facts.2⟩
  | numerals => exact keyword_check book.valid
  | currencies => exact loop book.valid
  | units => exact units_checked book
  | zones => exact loop fun x hit => portable (facts x hit)

end JsProof.Objects.Intl.Catalogue
