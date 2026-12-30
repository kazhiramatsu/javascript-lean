import Test262Reflexivity
import Test262IntlCatalogDisplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCatalogDisplay.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Catalogue
open Intl.Catalogue.Table

example : fromThree 65 90 65 = some (ascii "AZA") := by kernel_rfl
example : fromThree 65 90 66 ≠ some (ascii "AZA") := by decide
example {xs f n} (h : Grid xs f n) : n ≠ 17575 := by rw [counted h]; decide
example : ¬ Checked [ascii "ZZZ"] .currencyCode (fun _ => none) (ascii "ZZZ") := by
  intro h
  exact Bool.noConfusion (show true = false from h)
example : canonical .currencyCode (ascii "Y1Z") = none := by kernel_rfl

def special (l x : Text) := decide (l = ascii "de" ∧ x = ascii "phonebk")
def data : SortData :=
  ⟨id,special,fun _ => decide_eq_false (fun h => (by decide : ascii "standard" ≠ ascii "phonebk") h.2),
    fun _ => decide_eq_false (fun h => (by decide : ascii "search" ≠ ascii "phonebk") h.2)⟩

example : Tried data (ascii "phonebk") [ascii "ar",ascii "de",ascii "es"] true
    [ascii "ar",ascii "de"] :=
  .advance (readCo _ _ _) (by decide) (.found (readCo _ _ _) rfl)
example : resolved data (ascii "en") (ascii "search") = ascii "default" := by kernel_rfl
example : block true 2 = [ascii "Etc/GMT-1",ascii "Etc/GMT-2"] := by kernel_rfl
example : ¬ Visits [ascii "UTC"] required := by
  refine (unsupported ?_).2.1
  decide

example : required.length = 27 := by kernel_rfl

def header (s : String) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take (Read.bound "x") ts).isSome
  | _ => false

example : header "for(let x=0x41;x <= 0x5A; ++x){" = true := by kernel_rfl
example : header "for(let x=0x41;x < = 0x5A; ++x){" = false := by kernel_rfl
example : header "for(let x=0x41;x <= 0x5A; ++y){" = false := by kernel_rfl
example : header "for(let x=0x41;x <= 0x5A; + +x){" = false := by kernel_rfl
example : verify .currency .calendar = false := rfl
example : verify .collation .collation = true := rfl
example : ¬ Probe [] (fun _ => some (ascii "visible")) 65 68 80 :=
  (missingName (xs:=[]) (f:=fun _ => some (ascii "visible")) (i:=65) (j:=68) (k:=80)
    (name:=ascii "visible") (by decide) rfl (by decide)).1
example : Tried data (ascii "pinyin") locales false locales :=
  (missingSort (d:=data) (xs:=[ascii "pinyin"]) (x:=ascii "pinyin")
    (.head _) (fun _ _ => by decide +revert)).1

#print axioms JsProof.Test262.IntlCatalogDisplay.missingName
#print axioms JsProof.Test262.IntlCatalogDisplay.missingSort
#print axioms JsProof.Test262.IntlCatalogDisplay.passBoth
end JsProof.Test262.IntlCatalogDisplay.Checks
