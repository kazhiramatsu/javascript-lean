import Test262IntlZoneClock

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
open JsProof.Test262 JsProof.Objects
namespace ZoneClockExamples
open Intl.ZoneClock
open Intl.Options (ascii)

def epoch := ascii "1970-01-01T00:00:00Z"

example : Passed ⟨epoch,
    [⟨ascii "-0345",.parts 4 (ascii "8") (ascii "15")⟩,
     ⟨ascii "+00:00",.parts 5 (ascii "12") (ascii "00")⟩]⟩ := passed (by kernel_rfl)
example : Passed ⟨epoch,[⟨ascii "+05",.same (ascii "Etc/GMT-5")⟩]⟩ := passed (by kernel_rfl)
example : matchesZone (ascii "Etc/GMT+5") 300 = false := by kernel_rfl
example : matchesZone (ascii "Etc/GMT-5") 301 = false := by kernel_rfl
example : correct ⟨epoch,[⟨ascii "-0345",.parts 4 (ascii "8") (ascii "45")⟩]⟩ = false :=
  by kernel_rfl
example : safe 0 ⟨ascii "+24:00",.parts 4 (ascii "12") (ascii "00")⟩ = false := by kernel_rfl
example : legal [⟨ascii "+04",.same []⟩,⟨ascii "+04",.same []⟩] = false := by kernel_rfl

def filter (sep : String) :=
  match IntlZoneClock.lexAll ("let hour = res.filter((t) => t.type === 'hour')[0].value" ++ sep ++ "let") with
  | .ok ts => (IntlZoneClock.filter "hour" ts).isSome
  | _ => false

example : filter " " = false := by kernel_rfl
example : filter "/*\n*/" = true := by kernel_rfl
end ZoneClockExamples

#print axioms JsProof.Test262.IntlZoneClock.passBoth
#print axioms JsProof.Test262.IntlZoneClock.verified
#print axioms JsProof.Objects.Intl.ZoneClock.localTime
#print axioms JsProof.Objects.Intl.ZoneClock.shown
#print axioms JsProof.Objects.Intl.ZoneClock.numeric
#print axioms JsProof.Objects.Intl.ZoneClock.traversed
#print axioms JsProof.Objects.Intl.ZoneClock.projected
#print axioms JsProof.Objects.Intl.ZoneClock.equal
#print axioms JsProof.Objects.Intl.ZoneClock.checked
#print axioms JsProof.Objects.Intl.ZoneClock.sequenceChecked
#print axioms JsProof.Objects.Intl.ZoneClock.passed
