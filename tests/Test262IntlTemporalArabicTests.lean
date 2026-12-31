import Test262IntlTemporalArabic

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 13000
namespace JsProof.Test262.IntlTemporalArabic.Tests
open Objects
open Intl.TemporalArabic
open Intl.Options (ascii)
open Intl.TemporalWall (included)

def exampleProgram : Program := ⟨[1633,1635],[1641],[1633,1641]⟩

example : Passed exampleProgram := verified (by kernel_rfl)
example : verify {exampleProgram with highDay:=ascii "13"} = false := by kernel_rfl
example : verify {exampleProgram with highMonth:=[0x6F9]} = false := by kernel_rfl
example : included (literal true) (ascii "13") = .flag false := by kernel_rfl
example : included (literal false) [0x661,0x669] = .flag true := by kernel_rfl

def translated (source : String) : Bool :=
  match lexAll source with
  | .ok [⟨.str s,_⟩] => decide (s = day true)
  | _ => false

example : translated "'\\u0661\\u0663'" = true := by kernel_rfl
example : translated "'13'" = false := by kernel_rfl
example : translated "'\\u06f1\\u06f3'" = false := by kernel_rfl
end JsProof.Test262.IntlTemporalArabic.Tests

#print axioms JsProof.Test262.IntlTemporalArabic.passBoth
#print axioms JsProof.Test262.IntlTemporalArabic.verified
#print axioms JsProof.Test262.IntlTemporalArabic.constructed
#print axioms JsProof.Objects.Intl.TemporalArabic.listed
#print axioms JsProof.Objects.Intl.TemporalArabic.linear
#print axioms JsProof.Objects.Intl.TemporalArabic.days
#print axioms JsProof.Objects.Intl.TemporalArabic.stringHit
#print axioms JsProof.Objects.Intl.TemporalArabic.witness
#print axioms JsProof.Objects.Intl.TemporalArabic.upper
