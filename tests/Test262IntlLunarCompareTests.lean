import Test262IntlLunarCompare

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace LunarCompareExamples
open JsProof.Objects JsProof.Test262
open Intl.LunarCompare
open Intl.Options (ascii)

example : IntlLunarCompare.Passed false (IntlLunarCompare.schema false) :=
  IntlLunarCompare.verified (by kernel_rfl)
example : IntlLunarCompare.verify false (IntlLunarCompare.schema true) = false := by kernel_rfl
example : IntlLunarCompare.verify true {IntlLunarCompare.schema true with bound := 31} = false :=
  by kernel_rfl

example : decimal (ascii "005") = some 5 := by kernel_rfl
example : month true false (ascii "3bis") = some (.named "M03L") := by kernel_rfl
example : month true false (ascii "3bis") ≠ some (.named "M03") := by decide
example : month true true (ascii "Adar I") = some (.named "M05L") := by kernel_rfl
example : month true true (ascii "Adar II") = month true true (ascii "Adar") := by kernel_rfl
example : month false false (ascii "5") = some (.ordinal 5) := by kernel_rfl
example : month false false (ascii "Adar") = none := by kernel_rfl
example : month true false (ascii "bis") = none := by kernel_rfl
example : month false false (ascii "2bis") = none := by kernel_rfl

def simple (t : String) : Bool := Id.run do
  let .ok ts := IntlLunarCompare.lexAll t | return false
  let some [] := IntlLunarCompare.find "piece" "year" true ts | return false
  return true
example : simple "const piece=parts.find(({type})=>type==='year'||type==='relatedYear');" = true :=
  by kernel_rfl
example : simple "const piece=parts.find(({type})\n=>type==='year'||type==='relatedYear');" = false :=
  by kernel_rfl
example : simple "const piece=parts.find(({type})=>type==='year'||type==='yearName');" = false :=
  by kernel_rfl

def partialRow (l : Bool) (s : String) : Bool := Id.run do
  let .ok ts := IntlLunarCompare.lexAll s | return false
  let some [] := IntlLunarCompare.row l ts | return false
  return true
def body (bound : String) :=
  "; --isoYear) { const {year}=new Temporal.PlainDate(isoYear,1,1,calendar);" ++
  "for(let month=1; month<= " ++ bound ++ "; ++month){const date=Temporal.PlainDate.from(" ++
  "{calendar,year,month,day:maximumDaysPerMonth});const fields="
example : partialRow false (body "12") = true := by kernel_rfl
example : partialRow false (body "13") = false := by kernel_rfl
example : partialRow true (body "12") = false := by kernel_rfl

example : construct (.fixed .gregory) 2000 2 31 =
    some ⟨⟨2000,2,29⟩, Temporal.Civil.arithmetic .gregory 2000⟩ := by kernel_rfl
example : construct (.fixed .gregory) 1900 2 31 =
    some ⟨⟨1900,2,28⟩, Temporal.Civil.arithmetic .gregory 1900⟩ := by kernel_rfl
example : construct (.fixed .gregory) 2000 13 31 = none := by kernel_rfl
example : Split := Intl.LunarCompare.split
example : extract true false (output (ascii "29")) ≠ some (yielded 30) := by
  rw [distinct.2.1]
  intro bad
  contradiction

end LunarCompareExamples

#print axioms JsProof.Test262.IntlLunarCompare.passBoth
#print axioms JsProof.Test262.IntlLunarCompare.verified
#print axioms JsProof.Objects.Intl.LunarCompare.allMonths
#print axioms JsProof.Objects.Intl.LunarCompare.ordinary
#print axioms JsProof.Objects.Intl.LunarCompare.agreement
#print axioms JsProof.Objects.Intl.LunarCompare.seed2031
#print axioms JsProof.Objects.Intl.LunarCompare.built2030
#print axioms JsProof.Objects.Intl.LunarCompare.distinct
#print axioms JsProof.Objects.Intl.LunarCompare.split
