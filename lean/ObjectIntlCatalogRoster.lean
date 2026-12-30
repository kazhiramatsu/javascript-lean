import ObjectIntlCatalogCollation

/-!
An advertised option needs a witness in the ten-locale roster,
and a helper option offered by the roster must be advertised. Query
languages in order and break at the first matching resolution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Table
open Values (Text)
open Options (ascii)

structure Roster (xs helper : List Text) where
  sortData : SortData
  excluded : ∀ x ∈ xs, x ≠ ascii "default"
  canonical : ∀ x ∈ helper, Eligible x
  covered : ∀ x ∈ xs, Offers sortData locales x
  complete : ∀ x ∈ helper, Offers sortData locales x → x ∈ xs

def CollationChecks (xs helper : List Text) (r : Roster xs helper) :=
  Loop (fun x => Eligible x ∧ ∃ seen, Tried r.sortData x locales true seen) xs ∧
  Loop (fun x => Eligible x ∧ ∃ seen, Tried r.sortData x locales (supported x xs) seen) helper

theorem collations {xs helper} (p : Published .collations xs) (r : Roster xs helper) :
    CollationChecks xs helper r := by
  constructor
  · apply loop
    intro x hit
    have ok : Eligible x := ⟨p.valid _ hit,r.excluded _ hit⟩
    obtain ⟨b,seen,run,iff⟩ := tryAll r.sortData locales x ok
    rw [iff.mpr (r.covered x hit)] at run
    exact ⟨ok,seen,run⟩
  · apply loop
    intro x hit
    have ok := r.canonical _ hit
    obtain ⟨b,seen,run,iff⟩ := tryAll r.sortData locales x ok
    have same : supported x xs = b := by
      cases b with
      | true => exact supported_iff.mpr (r.complete _ hit (iff.mp rfl))
      | false =>
        cases h : supported x xs with
        | true => cases iff.mpr (r.covered _ (supported_iff.mp h))
        | false => rfl
    rw [same]
    exact ⟨ok,seen,run⟩

end JsProof.Objects.Intl.Catalogue.Table
