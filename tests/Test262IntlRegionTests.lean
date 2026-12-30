import Test262Reflexivity
import Test262IntlRegion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRegion.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Region

/-- The ordinary control and a deliberately ignored-subdivision path
diverge whenever the two observed controls differ. -/
def uk : Intl.Region.Key := ⟨ascii "en",ascii "gb"⟩
def us : Intl.Region.Key := ⟨ascii "en",ascii "us"⟩
def england : Locale := ⟨ascii "en",none,some (ascii "gb"),true,none⟩
def skipSubdivision := Locale.plain (ascii "en") none

example : decode (ascii "en-u-sd-gbeng") = some england := by kernel_rfl

theorem british (d : World) (different : d.read .hours uk ≠ d.read .hours us) :
    d.query .hours england = d.read .hours uk ∧
    d.query .hours skipSubdivision = d.read .hours us ∧
    d.query .hours england ≠ d.query .hours skipSubdivision :=
  ⟨rfl,rfl,different⟩

theorem reported (d : World) (a : d.read .hours uk = .list [ascii "h23"])
    (b : d.read .hours us = .list [ascii "h12"]) :
    d.query .hours england = .list [ascii "h23"] ∧
    d.query .hours skipSubdivision = .list [ascii "h12"] ∧
    d.query .hours england ≠ .list [ascii "h12"] := by
  refine ⟨a,b,?_⟩
  change d.read .hours uk ≠ _
  rw [a]
  intro h
  cases h

def caseOK (s r : String) :=
  match entry (ascii s) (ascii r) with
  | some p => verify (.levels .hours [p])
  | none => false

example : caseOK "en-US-u-sd-gbeng" "en-US" = true := by kernel_rfl
example : caseOK "en-US-u-sd-gbeng" "en-GB" = false := by kernel_rfl
example : caseOK "en-US-u-sd-gbeng-rg-frzzzz" "en-FR" = true := by kernel_rfl
example : caseOK "en-US-u-sd-gbeng-rg-frzzzz" "en-US" = false := by kernel_rfl
example : caseOK "en-US-u-rg-frzzzz-rg-frzzzz" "en-FR" = false := by kernel_rfl
example : caseOK "en" "en-GB" = false := by kernel_rfl

def checked (s : String) (k : Tokens → Bool) : Bool :=
  match lexAll s with
  | .ok t => k t
  | _ => false

def table : Tokens → Bool := fun ts =>
  match Read.array Read.level ts with
  | some (ps,[]) => verify (.levels .calendar ps)
  | _ => false

example : checked "[{description:'example',locale:'en-US-u-rg-jpzzzz',region:'en-JP'}]" table =
    true := by kernel_rfl
example : checked "[{description:'example',locale:'en-US-u-rg-jpzzzz',region:'en-US'}]" table =
    false := by kernel_rfl
example : checked "[{description:'example',locale:'en-US-u-rg-jpzzzz',region:'en-JP'}];" table =
    false := by kernel_rfl
example : checked "`${first}-${region}`" (fun _ => true) = false := by kernel_rfl

#print axioms JsProof.Test262.IntlRegion.Checks.british
#print axioms JsProof.Test262.IntlRegion.Checks.reported
#print axioms JsProof.Test262.IntlRegion.passBoth
end JsProof.Test262.IntlRegion.Checks
