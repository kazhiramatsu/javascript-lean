import Test262Reflexivity
import Test262IntlDatePlain

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 1000000

namespace JsProof.Test262.IntlDatePlain.Checks
open Objects
open Intl.Options (ascii)
open Intl.DatePlain

def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok t => parse t
  | .error _ => none

def prefixBody (locale name args : String) :=
  "const locale='" ++ locale ++ "';const timeZoneNameStyles=['long','short','shortOffset'," ++
  "'longOffset','shortGeneric','longGeneric'];const " ++ name ++ "=" ++ args ++ ";"

def enter := "for(const timeZoneNameStyle of timeZoneNameStyles){" ++
  "const dtf=new Intl.DateTimeFormat(locale,{timeZoneName:timeZoneNameStyle});"

def display (year gap method : String) :=
  prefixBody "en-US" "date" ("new Temporal.PlainDate(" ++ year ++ ",2,29)") ++ enter ++
  "const timeZoneDisplayName=dtf.formatToParts(Date.UTC(" ++ year ++
  ",1,29)).find(({type})=>{return " ++ gap ++ "type==='timeZoneName';}).value;" ++
  "const result=dtf." ++ method ++ "(date);assert.sameValue(typeof result,'string'," ++
  "`can format a PlainDate with timeZoneName = ${timeZoneNameStyle}`);" ++
  "assert.sameValue(result.indexOf(timeZoneDisplayName),-1," ++
  "`\"${result}\" should not include ${timeZoneDisplayName}`);}"

def splitCall (method args cal : String) :=
  prefixBody "en-US-u-ca-gregory" "md1" "new Temporal.PlainMonthDay(3,10,'gregory',2020)" ++
  "const md2=new Temporal.PlainMonthDay(3,12,'" ++ cal ++ "',2020);" ++ enter ++
  "const result=dtf." ++ method ++ "(" ++ args ++ ");" ++
  "assert(Array.isArray(result),`can format a PlainMonthDay with timeZoneName = ${timeZoneNameStyle}`);" ++
  "for(const {type} of result){assert.notSameValue(type,'timeZoneName'," ++
  "`formatting a PlainMonthDay with timeZoneName = ${timeZoneNameStyle} should not print a time zone`);}}"

example : (decode (display "2024" "" "format")).map (verify false) = some true := by kernel_rfl
example : (decode (display "2023" "" "format")).map (verify false) = some false := by kernel_rfl
example : decode (display "2024" "/*\n*/" "format") = none := by kernel_rfl
example : decode (display "2024" "" "formatToParts") = none := by kernel_rfl
example : (decode (splitCall "formatRangeToParts" "md1,md2" "gregory")).map
    (verify true) = some true := by kernel_rfl
example : (decode (splitCall "formatRangeToParts" "md1,md2" "iso8601")).map
    (verify true) = some false := by kernel_rfl
example : decode (splitCall "formatRangeToParts" "md2,md1" "gregory") = none := by kernel_rfl
example : checkOperand .time [.integer 24,.integer 0] = none := by kernel_rfl
example : checkOperand .yearMonth [.integer 2022,.integer 5,.text gregory,.integer 9] =
    some 1652097600000000000 := by kernel_rfl
example : checkOperand .dateTime [.integer 1970,.integer 1,.integer 1,.integer 0,.integer 1] =
    some 60000000000 := by kernel_rfl

def digits : Entry := ⟨.column .year,ascii "2024"⟩
def label : Entry := ⟨zone,ascii "UTC"⟩

example : Intl.DatePlain.lookup [digits,label,⟨zone,ascii "GMT"⟩] = some (ascii "UTC") := by kernel_rfl
example : Strings.Search.answer (render [digits]) label.text .nan .indexOf =
    .number (Values.Number.ofInt (-1)) := by kernel_rfl
example : Strings.Search.answer (render [⟨.literal,ascii "UTC"⟩]) label.text .nan .indexOf =
    .number (Values.Number.ofNat 0) := by kernel_rfl
example : ¬Fitted (plain .date) [label] := by
  intro allowed
  exact absent (allowed label (.head _)) rfl
example : ¬Marked [digits] := by
  rintro ⟨⟨x,m,h⟩,_⟩
  cases m with
  | head => cases h
  | tail _ empty => cases empty

#print axioms JsProof.Test262.IntlDatePlain.passBoth
#print axioms JsProof.Objects.Intl.DatePlain.produced
#print axioms JsProof.Objects.Intl.DatePlain.searched
#print axioms JsProof.Objects.Iteration.Indexed.Literal.passive_rows
#print axioms JsProof.Test262.IntlDatePlain.constructed

end JsProof.Test262.IntlDatePlain.Checks
