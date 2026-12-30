import Test262Reflexivity
import Test262IntlCatalogEntry

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCatalogEntry.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Catalogue

def inventory := [ascii "latn",ascii "arab"]

def backendEN : OptionsData inventory where
  catalog := ⟨ascii "latn",fun x => supported x inventory,by rfl⟩
  matchesList := fun _ => rfl

example : digits.length = 78 := by kernel_rfl
example : simple.length = 45 := by kernel_rfl
example : picked backendEN (ascii "arab") = ascii "arab" := by kernel_rfl
example : picked backendEN (ascii "deva") = ascii "latn" := by kernel_rfl
example : supported (ascii "deva") inventory = false := by kernel_rfl
example : selected [] .currencies () (ascii "EUR") = some (ascii "EUR") := by kernel_rfl
example : selected [] .currencies () (ascii "eur") = none := by kernel_rfl
example : selected [] .units () (ascii "inch") = some (ascii "inch") := by kernel_rfl
example : selected [] .units () (ascii "inches") = none := by kernel_rfl

def zones : List Zone :=
  [⟨ascii "Asia/Calcutta",ascii "Asia/Kolkata"⟩,⟨ascii "Asia/Kolkata",ascii "Asia/Kolkata"⟩]
example : Intl.Catalogue.lookup (ascii "asia/calcutta") zones = some (ascii "Asia/Kolkata") := by kernel_rfl
example : Intl.Catalogue.lookup (ascii "Asia/Kolkata") zones = some (ascii "Asia/Kolkata") := by kernel_rfl
example : Intl.Catalogue.lookup (ascii "utc") zones = none := by kernel_rfl

example : verify false (.observe .zones .dateTime false) = true := by kernel_rfl
example : verify true (.observe .zones .dateTime false) = false := by kernel_rfl
example : verify true (.observe .calendars .number true) = false := by kernel_rfl
example : verify false .mapping = false := by kernel_rfl

def startOK (s : String) :=
  match lexAll s with
  | .ok xs => match Read.start xs with
    | some (.numerals,[]) => true
    | _ => false
  | _ => false

example : startOK "const numberingSystems = Intl.supportedValuesOf('numberingSystem');" =
    true := by kernel_rfl
example : startOK "const numbers = Intl.supportedValuesOf('numberingSystem');" =
    false := by kernel_rfl
example : startOK "const numberingSystems = Intl.supportedValuesOf('NumberingSystem');" =
    false := by kernel_rfl

#print axioms JsProof.Test262.IntlCatalogEntry.Checks.first
#print axioms JsProof.Test262.IntlCatalogEntry.Checks.second
#print axioms JsProof.Test262.IntlCatalogEntry.Checks.primary
#print axioms JsProof.Test262.IntlCatalogEntry.passBoth
end JsProof.Test262.IntlCatalogEntry.Checks
