import Test262IntlPluralDecimal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IntlPluralDecimal.Tests
open Values Objects
open Intl.PluralDecimal
open Intl.Options (ascii)

def toy (input : Text) : Intl.MathRange.Category := if input = [49] then .one else .other

example (i h) : ¬ equal .ceil false i toy h true :=
  (first_failure (label:=toy) (by intro bad;cases bad) i h).2

example (i h) : ¬ equal .floor false i toy h true :=
  fun bad => by have no := (comparisons .floor false i toy h).2.mp bad;cases no

example (d i h) : equal d true i toy h true :=
  (comparisons d true i toy h).2.mpr rfl

example (d i h) : equal d false i (fun _ => .other) h true :=
  (comparisons d false i _ h).2.mpr rfl

example : verify [.floor,.ceil] = false := by kernel_rfl

def header (s : String) :=
  match lexAll s with
  | .ok ts => (IntlDateFraction.take (constructor .floor) ts).any List.isEmpty
  | _ => false

example : header "const plFloor=new Intl.PluralRules('en',{roundingMode:'floor',maximumFractionDigits:0,});" = true := by kernel_rfl
example : header "const plFloor=new Intl.PluralRules('en',{roundingMode:'ceil',maximumFractionDigits:0,});" = false := by kernel_rfl
example : header "const plFloor=new Intl.PluralRules('en',{roundingMode:'floor',maximumFractionDigits:2,});" = false := by kernel_rfl
example : (lexAll "1.0000000000000001").toOption ≠
    (lexAll "'1.0000000000000001'").toOption := by intro bad;cases bad

end JsProof.Test262.IntlPluralDecimal.Tests

#print axioms JsProof.Test262.IntlPluralDecimal.passBoth
#print axioms JsProof.Test262.IntlPluralDecimal.verified
#print axioms JsProof.Test262.IntlPluralDecimal.first_failure
#print axioms JsProof.Objects.Intl.PluralDecimal.configured
#print axioms JsProof.Objects.Intl.PluralDecimal.produced
