import Test262Reflexivity
import Test262IntlCatalogShape

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCatalogShape.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Catalogue

example : Sorted [ascii "CAD", ascii "USD"] :=
  .cons (by intro x h; cases h with
            | head => exact ⟨by kernel_rfl, by decide⟩
            | tail _ h => cases h)
    (.cons (by intro _ h; cases h) .nil)

example (x : Text) : ¬ Sorted [x,x] := by
  intro h
  cases h with
  | cons pair _ => exact (pair x (.head [])).2 rfl

example : zoneTest (ascii "UTC") = true := by kernel_rfl
example : zoneTest (ascii "America/Los_Angeles") = true := by kernel_rfl
example : zoneTest (ascii "Etc/GMT-12") = true := by kernel_rfl
example : zoneTest (ascii "Etc/UTC") = false := by kernel_rfl
example : zoneTest (ascii "Etc/GMT") = false := by kernel_rfl
example : zoneTest (ascii "A/../B") = false := by kernel_rfl
example : zoneTest (ascii "Etc/GMT--9") = false := by kernel_rfl
example : hasPer (ascii "liter-per-minute") = true := by kernel_rfl
example : render (fun _ => none) (ascii "ISLAMIC-CIVIL") = some (ascii "islamic-civil") := by kernel_rfl
example : render (fun _ => some (ascii "gregory")) (ascii "pre") ≠ some (ascii "pre") := by decide
example : render (fun _ => none) (ascii "true") = some [] := by kernel_rfl
example : render (fun _ => none) (ascii "xx-abc") = none := by kernel_rfl
example : verify false .zones = false := by kernel_rfl
example : verify true .currencies = false := by kernel_rfl
example : verify true .units = true := by kernel_rfl

def reader (s : String) :=
  match lexAll s with
  | .ok t => parse t
  | _ => none

example : reader "const units = Intl.supportedValuesOf('currency');" = none := by kernel_rfl
example : reader "const units = Intl.supportedValuesOf('unit');" = none := by kernel_rfl
example : Read.after (bytes "abc/") (bytes "abcX/") = none := by kernel_rfl
#print axioms JsProof.Test262.IntlCatalogShape.passBoth
end JsProof.Test262.IntlCatalogShape.Checks
