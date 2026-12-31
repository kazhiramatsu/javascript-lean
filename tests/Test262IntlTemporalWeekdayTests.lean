import Test262IntlTemporalWeekday

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 14000
namespace JsProof.Test262.IntlTemporalWeekday.Tests
open Objects
open Intl.TemporalWeekday
open Intl.Options (ascii)

def selector (source : String) : Bool :=
  match lexAll source with
  | .ok ts => match choose true "xs" "ys" "day" ts with
    | some [] => true
    | _ => false
  | .error _ => false

def body (gap : String) := "var ys=xs.filter(function(p){return" ++ gap ++
  "p.type==='day';});"
example : selector (body " ") = true := by kernel_rfl
example : selector (body "\n") = false := by kernel_rfl
example : selector (body "/*\r*/") = false := by kernel_rfl
example : selector (body " " ++ "f();") = false := by kernel_rfl

def sample : Program := ⟨⟨false,false⟩,names false,names true,day false,day true⟩
example : Passed sample := verified (by kernel_rfl)
example : verify {sample with lowDay:=ascii "20"} = false := by kernel_rfl
example : verify {sample with short:=[]} = false := by kernel_rfl
example : verify {sample with long:=(names false).tail} = false := by kernel_rfl
example : Passed {sample with form:=⟨true,true⟩,short:=[]} := verified (by kernel_rfl)

theorem representative :
    Temporal.Projection.weekday ⟨2179,4,19⟩ =
      Temporal.Projection.weekday (Intl.TemporalLimit.civil .date false) ∧
    Temporal.Projection.weekday ⟨2560,9,13⟩ =
      Temporal.Projection.weekday (Intl.TemporalLimit.civil .date true) := by decide +kernel

example : spelling true false = ascii "Mon" := by kernel_rfl
example : spelling false true = ascii "Saturday" := by kernel_rfl
example : first (equals (ascii "13")) [day false,day true] = some 1 := by kernel_rfl
example : first (equals (ascii "14")) [day false,day true] = none := by kernel_rfl
example : values wd (records false true .finish) = [ascii "Saturday"] := by kernel_rfl
example : values dd (records false false .start) = [ascii "19"] := by kernel_rfl
end JsProof.Test262.IntlTemporalWeekday.Tests

#print axioms JsProof.Test262.IntlTemporalWeekday.passBoth
#print axioms JsProof.Test262.IntlTemporalWeekday.verified
#print axioms JsProof.Test262.IntlTemporalWeekday.selection
#print axioms JsProof.Test262.IntlTemporalWeekday.evaluation
#print axioms JsProof.Objects.Intl.TemporalWeekday.possible
#print axioms JsProof.Objects.Intl.TemporalWeekday.contains
#print axioms JsProof.Objects.Intl.TemporalWeekday.single
#print axioms JsProof.Objects.Intl.TemporalWeekday.allStrings
#print axioms JsProof.Objects.Intl.TemporalWeekday.interval
#print axioms JsProof.Objects.Intl.TemporalWeekday.civilWeek
#print axioms JsProof.Objects.Intl.TemporalWeekday.stops
#print axioms JsProof.Objects.Intl.TemporalWeekday.reaches
#print axioms JsProof.Objects.Intl.TemporalWeekday.index
#print axioms JsProof.Objects.Intl.TemporalWeekday.member
#print axioms JsProof.Objects.Intl.TemporalWeekday.someWeekday
#print axioms JsProof.Objects.Intl.TemporalWeekday.days
#print axioms JsProof.Objects.Intl.TemporalWeekday.ReadOut.size
#print axioms JsProof.Objects.Intl.TemporalWeekday.scanned
#print axioms JsProof.Objects.Intl.TemporalWeekday.filtered
#print axioms JsProof.Objects.Intl.TemporalWeekday.firstField
