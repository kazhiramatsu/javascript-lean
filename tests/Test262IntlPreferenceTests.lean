import Test262Reflexivity
import Test262IntlPreference

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPreference.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Preference

def clock : Program := .choices .cycle (List.replicate 5 .customHour)
def casing : Program := .choices .casing (List.replicate 5 .customNo)
def numericOnly : Program := .booleans (List.replicate 8 (.hook,true))

example : verify false clock = true := by kernel_rfl
example : verify true clock = false := by kernel_rfl
example : verify true casing = true := by kernel_rfl
example : verify false casing = false := by kernel_rfl
example : verify true (.choices .cycle (List.replicate 5 .no)) = false := by kernel_rfl
example : verify false (.choices .cycle (List.replicate 5 (.text (ascii "h00")))) = false :=
  by kernel_rfl
example : verify true numericOnly = true := by kernel_rfl
example : verify true (.booleans (List.replicate 8 (.hook,false))) = false := by kernel_rfl
example : verify true (.booleans (List.replicate 8 (.falseText,false))) = false := by kernel_rfl
example : verify true (.missing (ascii "en") (ascii "en-u-kn") false) = true := by kernel_rfl
example : verify true (.missing (ascii "en") (ascii "en-u-kn-false") false) = false := by kernel_rfl

example : Completed ⟨false,false⟩ clock.rows :=
  (verified (p:=clock) (feature:=false) (by kernel_rfl)).mandatory _
example : ¬ Completed ⟨false,true⟩ casing.rows := by
  intro impossible
  have gate := (verified (p:=casing) (feature:=true) (by kernel_rfl)).completion_iff ⟨false,true⟩
  cases gate.mp impossible
example : ¬ Completed ⟨true,false⟩ numericOnly.rows := by
  intro impossible
  have gate := (verified (p:=numericOnly) (feature:=true) (by kernel_rfl)).completion_iff ⟨true,false⟩
  cases gate.mp impossible

def readWord (s : String) : Option Word := do
  let .ok ts := lexAll s | none
  let (x,[]) ← Read.word ts | none
  return x
example : readWord "{toString(){return false;}}" = some .customNo := by kernel_rfl
example : readWord "{toString(){return\nfalse;}}" = none := by kernel_rfl
example : readWord "{toString(){return 'h11';}}" = none := by kernel_rfl
example : readWord "false" = some .no := by kernel_rfl
example : readWord "'false'" = some (.text (ascii "false")) := by kernel_rfl
example : IntlLocaleRange.half = .ofBits 0x3fe0000000000000 := rfl
example : Decimal.ofParts false 5 (-1) = some IntlLocaleRange.half := IntlLocaleRange.half_exact
#print axioms JsProof.Test262.IntlPreference.passBoth
#print axioms JsProof.Test262.IntlPreference.Passed.completion_iff
end JsProof.Test262.IntlPreference.Checks
