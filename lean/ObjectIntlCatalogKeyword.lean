import ObjectIntlCatalogProbe
import ObjectIntlCatalogArrays
import Test262Reflexivity

/-!
Fixed-point checks for already canonical Unicode keywords. Only
canonical identifiers have no applicable alias and no Boolean true
shortening. The regular expression tests above the Locale calls
require nonempty 3–8 character alphanumeric parts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Options (ascii)

def keyword (x : Text) := x.map Language.lower
def recognized (x : Text) := (LocaleOptions.split x).all LocaleOptions.typePart

def render (alias : Text → Option Text) (x : Text) : Option Text := do
  guard (recognized x)
  let y := (alias (keyword x)).getD (keyword x)
  return if y = ascii "true" then [] else y

structure Current (xs : List Text) where
  alias : Text → Option Text
  stable : ∀ x ∈ xs, alias x = none
  notTrue : ∀ x ∈ xs, x ≠ ascii "true"

def Checks (xs : List Text) :=
  Loop (fun x => recognized x = true) xs ∧
    ∀ data : Current xs, Loop (fun x => render data.alias x = some x) xs

theorem keyword_check {xs : List Text} (ok : ∀ x ∈ xs, inType x = true) :
    Checks xs := by
  have property (x : Text) (hit : x ∈ xs) : recognized x = true ∧ keyword x = x := by
    have facts := ok x hit
    rw [inType,Bool.and_eq_true] at facts
    exact ⟨facts.1,of_decide_eq_true facts.2⟩
  refine ⟨loop (fun x hit => (property x hit).1),fun h => loop ?_⟩
  intro x hit
  obtain ⟨shape,lower⟩ := property x hit
  unfold render
  rw [shape,lower,h.stable _ hit]
  change some (if x = ascii "true" then [] else x) = _
  rw [ite_eq_right (h.notTrue x hit)]

def hasPer : Text → Bool
  | [] => false
  | c::rest => (c == 45 && rest.take 4 == [112,101,114,45]) || hasPer rest

theorem simple_sanctioned : simple.all (fun u => !hasPer u) = true := by kernel_rfl

def UnitsChecked (xs : List Text) :=
  ∀ helper : List Text, (∀ x ∈ simple, x ∈ helper) →
    Loop (fun x => supported x helper = true ∧ hasPer x = false) xs

theorem units_checked {xs} (book : Published .units xs) : UnitsChecked xs := by
  intro helper known
  apply loop
  intro x hit
  have mem := supported_iff.mp (book.valid x hit)
  refine ⟨supported_iff.mpr (known x mem),?_⟩
  have fact := (Values.checked_all ..).mp simple_sanctioned x mem
  exact (Bool.not_eq_true' ..).mp fact

end JsProof.Objects.Intl.Catalogue
