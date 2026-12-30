import Test262Reflexivity
import Test262IntlDurationComponents

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 95000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationComponents.Checks
open Objects Values

open Intl.Options (ascii)
open Intl.Duration Intl.Duration.Render

def clockControl : Fields := [(.days,8),(.hours,6),(.minutes,9),(.seconds,42)]
def fracControl : Fields := [(.seconds,5),(.milliseconds,2),(.microseconds,17),(.nanoseconds,8)]

example : checkClock clockControl = true := by kernel_rfl
example : checkClock [(.minutes,4),(.seconds,7)] = false := by kernel_rfl
example : decimal fracControl true = ascii "2.017008" := by kernel_rfl
example : decimal fracControl false = ascii "17.008" := by kernel_rfl
example : checkSplit fracControl = true := by kernel_rfl

def partialA : Half := ⟨0,ascii "4.3",[(.seconds,4),(.milliseconds,300)]⟩
def partialB : Half := ⟨3,ascii "0.0219",[(.milliseconds,21),(.microseconds,900)]⟩
def partialC : Half := ⟨6,ascii "0.0000046",[(.microseconds,4),(.nanoseconds,600)]⟩
example : checkHalf partialA = true := by kernel_rfl
example : checkHalf partialB = true := by kernel_rfl
example : checkHalf partialC = true := by kernel_rfl
example : checkHalf {partialA with amount := ascii "3.1"} = false := by kernel_rfl
example : checkHalf {partialB with amount := ascii "0.02190"} = false := by kernel_rfl
example : checkHalf {partialC with width := 10} = false := by kernel_rfl
def exampleOptions : StyleMap := Styles.ordered.map (fun k => (k,if k == .days then .short else .narrow))
def exampleDuration : Fields := Styles.ordered.map (fun k => (k,if k == .days then 0 else 2))
example : checkEnumeration exampleDuration = true := by kernel_rfl
example : checkEnumeration exampleDuration.reverse = false := by kernel_rfl
example : checkVaried exampleDuration [exampleOptions] = true := by kernel_rfl
example : checkVaried exampleDuration [] = false := by kernel_rfl
example : checkStyle exampleDuration exampleOptions.reverse = false := by kernel_rfl
example : checkStyle exampleDuration (Styles.ordered.map (fun k => (k,.digital))) = false :=
    by kernel_rfl
example : checkRows [partialB,partialA,partialC] = true := by kernel_rfl
example : checkRows [] = false := by kernel_rfl
def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok ts => parse ts
  | .error _ => none

def synthetic (literal : String) :=
  "const durations=[{fractionalDigits:3,numericValue:" ++ literal ++
  ",duration:{milliseconds:21,microseconds:900}}];" ++
  "for(const {numericValue,fractionalDigits,duration} of durations){" ++
  "const df=new Intl.DurationFormat('en',{seconds:'numeric',fractionalDigits});" ++
  "const nf=new Intl.NumberFormat('en',{maximumFractionDigits:fractionalDigits," ++
  "roundingMode:'trunc'});const expected=nf.format(numericValue);" ++
  "assert.sameValue(df.format(duration),expected," ++
  "'Intl.DurationFormat should format seconds, milliseconds and microseconds with " ++
  "`roundingMode: \"trunc\"`');}"

example : (decode (synthetic "0.0219")).map verify = some true := by kernel_rfl
example : (decode (synthetic "0.0249")).map verify = some false := by kernel_rfl
example : decode (synthetic "'0.0219'") = none := by kernel_rfl
example : decode (synthetic "0.0x219") = none := by kernel_rfl
example : decode (synthetic "0.0219" ++ "other();") = none := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationComponents.passBoth
#print axioms JsProof.Objects.Intl.Duration.Render.Cells.compared
#print axioms JsProof.Objects.Intl.Duration.Render.Cells.reversal
#print axioms JsProof.Test262.IntlDurationComponents.varied
#print axioms JsProof.Test262.IntlDurationComponents.batch
#print axioms JsProof.Test262.IntlDurationComponents.splitInput
#print axioms JsProof.Test262.IntlDurationComponents.clockedInput
end JsProof.Test262.IntlDurationComponents.Checks
