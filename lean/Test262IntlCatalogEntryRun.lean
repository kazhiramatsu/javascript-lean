import Test262IntlCatalogEntryRead
import ObjectIntlCatalogProbe

/-!
Two enumeration paths. Supported-name assertions visit every
entry. A helper traversal runs on its own input order, including
unsupported identifiers, and has both positive and negative cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogEntry
open Values Objects


open Intl.Catalogue

def related : KeyType → Intl.Service → Bool → Bool
  | .calendars,.dateTime,true
  | .numerals,.number,true
  | .numerals,.dateTime,true
  | .numerals,.relative,true
  | .numerals,.duration,false
  | .currencies,.number,false
  | .zones,.dateTime,false
  | .units,.number,true => true
  | _,_,_ => false

def verify (helpers : Bool) : Program → Bool
  | .mapping => helpers
  | .observe k s twice => decide (helpers = twice) && related k s twice

def Passed (helpers : Bool) : Program → Prop
  | .mapping =>
    helpers = true ∧ ∀ xs, Published .numerals xs →
      (∀ p h, Intl.Canonical.Created (S:=Unit) p h xs) ∧
      ∀ keys : List Text, (∀ x ∈ keys, x ∈ digits) →
        Loop (fun x => supported x xs = true) keys
  | .observe k s twice =>
    helpers = twice ∧ related k s twice = true ∧
    ∀ xs, Published k xs → ∀ d : backend xs k,
      FirstPass k xs d ∧
        (twice = true → ∀ ys : List Text, (∀ y ∈ ys, helperKey k y) →
          Loop (agrees k xs d) ys)

theorem verified {helpers p} (h : verify helpers p = true) : Passed helpers p := by
  cases p with
  | mapping =>
    refine ⟨h,?_⟩
    intro xs book
    exact ⟨fun p h => Intl.Canonical.created p h book.lengths,fun _ names => digitKeys book names⟩
  | observe k s twice =>
    rw [verify,Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1,h.2,
      fun _ book d => ⟨first book d,fun _ _ names => second book d names⟩⟩
end JsProof.Test262.IntlCatalogEntry
