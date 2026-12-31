import Test262IntlTemporalWeekdaySyntax

/-!
Read the find/filter selection, dereference, loop and checked indexOf
calls separately. The lower and upper day labels stay as source operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWeekday
open Values (Text Number)
open Objects


open Intl.TemporalLimit (Calendar Shape)
open Intl.TemporalWeekday
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate)
open JsProof.Test262.Runtime (Lexeme)
open IntlTemporalLimit (operand name assign boundName)

def choose (range : Bool) (table target column : String) (ts : Tokens) : Option Tokens := do
  let t ← assign target ts
  let t ← take [.word table,.dot,.word (if range then "filter" else "find"),.lp,
    .word "function",.lp,.word "p",.rp,.lc,.word "return"] t
  immediate [.word "p",.dot,.word "type",.same,.str (ascii column),.semi,.rc,.rp,.semi] t

def finish (txt : String) := take [.comma,.str (ascii txt),.rp,.semi]

def present (high : Bool) (key object : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word key,.comma,.word "undefined"] ts
  let lead := if high then "max date " else ""
  finish (lead ++ "formatToParts should include a " ++ object ++ " part") t

def valid (key : Words) (high : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if high then some ts else take [.word "var"] ts
  let t ← take [.word "isValidWeekday",.eq,.word "weekdays",.dot,.word "indexOf",.lp] t
  let t ← take [.dot,.word "value",.rp,.word ">=",.number 0,.semi] (← take key t)
  let head := if high then "max date " else ""
  let t ← take [.word "assert",.lp,.word "isValidWeekday",.comma,.str (ascii
    (head ++ "weekday part should be a valid weekday name, got: ")),.plus] t
  take [.dot,.word "value",.rp,.semi] (← take key t)

def loadWeekday (high : Bool) (ts : Tokens) : Option Tokens := do
  let table := if high then "maxParts" else "parts"
  let key := if high then "maxWeekdayPart" else "weekdayPart"
  let t ← invocation ⟨false,true⟩ high table ts
  present high key "weekday" (← choose false table key "weekday" t)

def readDay (high : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let table := if high then "maxParts" else "parts"
  let key := if high then "maxDayPart" else "dayPart"
  let t ← valid [.word (if high then "maxWeekdayPart" else "weekdayPart")] high ts
  let t ← present high key "day" (← choose false table key "day" t)
  let (x,t) ← string (← take [.word "assert",.dot,.word "sameValue",.lp,.word key,
    .dot,.word "value",.comma] t)
  return (x,← finish (if high then "max date day part should be 13" else "day part should be 19") t)

def singleParts (ts : Tokens) : Option Program := do
  let (names,t) ← array false (← loadWeekday false ts)
  let (a,t) ← readDay false t
  let (b,[]) ← readDay true (← loadWeekday true t) | none
  return ⟨⟨false,true⟩,names,[],a,b⟩

def rangeLoop (ts : Tokens) : Option Tokens := do
  let t ← choose true "parts" "weekdayParts" "weekday" ts
  let t ← finish "formatRangeToParts should include weekday parts"
    (← take [.word "assert",.lp,.word "weekdayParts",.dot,.word "length",.word ">",.number 0] t)
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",
    .word "<",.word "weekdayParts",.dot,.word "length",.semi,.word "i",.increment,.rp,.lc] t
  take [.rc] (← valid [.word "weekdayParts",.lb,.word "i",.rb] false t)

def mapped (ts : Tokens) : Option Tokens := do
  let t ← choose true "parts" "dayParts" "day" ts
  let t ← finish "formatRangeToParts should include day parts for both dates"
    (← take [.word "assert",.lp,.word "dayParts",.dot,.word "length",.word ">=",.number 2] t)
  let t ← take [.word "dayParts",.dot,.word "map",.lp,.word "function",.lp,.word "p",
    .rp,.lc,.word "return"] (← assign "dayValues" t)
  immediate [.word "p",.dot,.word "value",.semi,.rc,.rp,.semi] t

def checkDay (high : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (x,t) ← string (← take [.word "assert",.lp,.word "dayValues",.dot,.word "indexOf",.lp] ts)
  let t ← take [.rp,.word ">=",.number 0] t
  return (x,← finish (if high then "day parts should include 13 for max date"
    else "day parts should include 19 for min date") t)

def intervalParts (names : List Text) (ts : Tokens) : Option Program := do
  let form : Form := ⟨true,true⟩
  let t ← mapped (← rangeLoop (← invocation form false "parts" ts))
  let (a,t) ← checkDay false t
  let (b,[]) ← checkDay true t | none
  return ⟨form,names,[],a,b⟩

end JsProof.Test262.IntlTemporalWeekday
