import Test262Reflexivity
import Test262IntlDecimalRound

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDecimalRound.Checks
open Objects Values

open Intl.Round
open Intl.Options (ascii)

def double (m : Mode) : Settings := ⟨⟨none,some ⟨1,2⟩,1,.auto⟩,m,1,false,true⟩
def exactFixed (m : Mode) (step : Nat) : Settings :=
  ⟨⟨some ⟨2,2⟩,none,step,.auto⟩,m,1,false,true⟩
def trial (s : Settings) (x y : String) := check s (ascii x) (ascii y)

example : trial (double .halfEven) "7.25" "7.2" = true := by kernel_rfl
example : trial (double .halfEven) "7.35" "7.4" = true := by kernel_rfl
example : trial (double .halfEven) "-3.55" "-3.5" = false := by kernel_rfl
example : trial (double .halfFloor) "-3.55" "-3.6" = true := by kernel_rfl
example : trial (double .halfCeil) "-3.55" "-3.5" = true := by kernel_rfl
example : trial (double .halfExpand) "-9.95" "-10" = true := by kernel_rfl
example : trial (double .halfTrunc) "-9.95" "-9.9" = true := by kernel_rfl
example : trial (double .trunc) "-0" "0" = false := by kernel_rfl
example : trial (double .floor) "-0.0003179" "-0.00032" = true := by kernel_rfl
example : trial (double .ceil) "-0.0003179" "-0.00031" = true := by kernel_rfl
example : trial (double .expand) "0.0003101" "0.00032" = true := by kernel_rfl
example : trial (double .halfEven) "0.00365" "0.0036" = true := by kernel_rfl
example : trial (double .halfEven) "999999999999999999999999" "1000000000000000000000000" = true :=
  by kernel_rfl
example : trial (exactFixed .halfEven 25) "7.125" "7.00" = true := by kernel_rfl
example : trial (exactFixed .halfEven 25) "7.375" "7.50" = true := by kernel_rfl
example : trial (exactFixed .halfEven 25) "-0.125" "-0.00" = true := by kernel_rfl
example : trial (exactFixed .halfEven 0) "-0.125" "-0.00" = false := by kernel_rfl
example : trial (exactFixed .halfEven 1) "-1..2" "-1.20" = false := by kernel_rfl

def call (key : String) : Suite :=
  ⟨[("useGrouping",.disabled),("maximumSignificantDigits",.number 2),
    (key,.number 3)],[([52,46,54,57],[52,46,55])]⟩
example : (call "minimumFractionDigitsDigits").verify = true := by kernel_rfl
example : (call "minimumSignificantDigits").verify = false := by kernel_rfl

def noneAvailable : Environment := ⟨fun _ _ => false,fun _ _ _ => ⟨[],[46],[]⟩⟩
example : ¬ Required noneAvailable := by
  intro h
  obtain ⟨_,_,hit⟩ := h.active .thai
  contradiction
example : (captures .hanidec [45,22235,46,20108]) = some ⟨[45],[46],[]⟩ := by kernel_rfl
example : (captures .latn [45,51,52]) = none := by kernel_rfl

#print axioms JsProof.Test262.IntlDecimalRound.passBoth
end JsProof.Test262.IntlDecimalRound.Checks
