import Test262Reflexivity
import Test262IntlFirstDay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlFirstDay.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Weekday
def checkBody (s : String) : Bool :=
  match lexAll s with
  | .ok ts => match parse ts with
    | some p => verify p
    | _ => false
  | _ => false

def one (a b : String) :=
  "const validFirstDayOfWeekIds=[['en-u-fw-" ++ a ++ "'," ++ b ++ "],];" ++
  "for(const [id,expected] of validFirstDayOfWeekIds){" ++
  "assert.sameValue(new Intl.Locale(id).getWeekInfo().firstDay,expected,`tag ${id} -> ${expected}`);}"

example : checkBody (one "SUn" "7") = true := by kernel_rfl
example : checkBody (one "SUn" "1") = false := by kernel_rfl
example : checkBody (one "tom" "1") = false := by kernel_rfl
example : checkBody (one "true" "1") = false := by kernel_rfl
example : checkBody (one "fri" "5" ++ "void 0;") = false := by kernel_rfl

example : verify ⟨.option,[
  ⟨.text (ascii "fran-cais"),.text (ascii "fran-cais")⟩,
  ⟨.flag true,.text []⟩,⟨.nan,.text (ascii "nan")⟩,
  ⟨.infinity,.text (ascii "infinity")⟩,⟨.big .four,.text (ascii "thu")⟩]⟩
    = true := by kernel_rfl

example : verify ⟨.optionWeek,[⟨.negativeZero,.ordinal 7⟩,⟨.number .one,.ordinal 1⟩]⟩ = true := by kernel_rfl
example : verify ⟨.optionWeek,[⟨.negativeZero,.ordinal 0⟩]⟩ = false := by kernel_rfl
example : verify ⟨.rendered,[⟨.negativeZero,.text (ascii "en-u-fw-wed")⟩]⟩ = false := by kernel_rfl
example : verify ⟨.rendered,[⟨.flag true,.text (ascii "en-u-fw")⟩]⟩ = true := by kernel_rfl
example : verify ⟨.id,[⟨.text (ascii "EN-u-fw-True"),.text []⟩]⟩ = true := by kernel_rfl
example : verify ⟨.option,[⟨.text (ascii "23"),.text (ascii "23")⟩]⟩ = false := by kernel_rfl
example (w : Intl.Info.Week) : choose w (ascii "unknown") = w := fallback (s:=ascii "unknown") rfl w


def option (syntaxIn : String) :=
  "const validFirstDayOfWeekOptions=[[" ++ syntaxIn ++ ",'fri']];" ++
  "for(const [firstDayOfWeek, expected] of validFirstDayOfWeekOptions){" ++
  "assert.sameValue(new Intl.Locale('en',{firstDayOfWeek}).firstDayOfWeek,expected,`a${firstDayOfWeek}${expected}`);" ++
  "assert.sameValue(new Intl.Locale('en-u-fw-WED',{firstDayOfWeek}).firstDayOfWeek,expected,`b${firstDayOfWeek}${expected}`);" ++
  "let upperCase=String(firstDayOfWeek).toUpperCase();" ++
  "assert.sameValue(new Intl.Locale('en',{firstDayOfWeek:upperCase}).firstDayOfWeek,expected,`c${upperCase}${expected}`);}"

example : checkBody (option "5n") = true := by kernel_rfl
example : checkBody (option "5 n") = false := by kernel_rfl
example : checkBody (option "05n") = false := by kernel_rfl
example : checkBody (option "4") = false := by kernel_rfl

#print axioms JsProof.Test262.IntlFirstDay.Input.converted
#print axioms JsProof.Test262.IntlFirstDay.passBoth
end JsProof.Test262.IntlFirstDay.Checks
