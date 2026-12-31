import Test262IntlDayPeriodCollect

/-!
The relative-index helper, transition order, counter update,
numeric formatter, numeric parts helper and last loop must consume
the entire body. A return expression may not cross a line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDayPeriod
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.DayPeriod (Width)
open PromiseMethod (take Reader)
open Intl.Options (ascii)

def relative (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "arrayAt",.lp,.word "arr",.comma,.word "relIndex",
    .rp,.lc,.word "var",.word "realIndex",.eq,.word "relIndex",.word "<",.number 0,
    .word "?",.word "arr",.dot,.word "length",.plus,.word "relIndex",.colon,
    .word "relIndex",.semi] ts
  let ts ← take [.word "if",.lp,.word "realIndex",.word "<",.number 0,.word "||",
    .word "realIndex",.word ">=",.word "arr",.dot,.word "length",.rp,.word "return"] ts
  let ts ← noLine (.word "undefined") ts
  let ts ← take [.semi,.word "return"] ts
  let ts ← noLine (.word "arr") ts
  take [.lb,.word "realIndex",.rb,.semi,.rc] ts

def same : Words := [.word "assert",.dot,.word "sameValue",.lp]

def previous (array index : String) : Words :=
  [.word "arrayAt",.lp,.word array,.comma,.word index,.minus,.number 1,.rp]

def transition (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "transitionCount",.eq,.number 0,.semi] ts
  let ts ← loop ts
  let ts ← take ([.word "var",.word "dayPeriod",.eq] ++ indexed "observedDayPeriods" ++
    [.semi,.word "var",.word "prevDayPeriod",.eq] ++ previous "observedDayPeriods" "h" ++
    [.semi,.word "if",.lp,.word "dayPeriod",.same,.word "prevDayPeriod",.rp,
      .word "continue",.semi,.word "transitionCount"]) ts
  let ts ← noLine .increment ts
  let ts ← take ([.semi,.word "var",.word "i",.eq,.word "expectedDayPeriods"] ++
    find ++ [.semi] ++ same ++ [.word "prevDayPeriod",.comma] ++
    previous "expectedDayPeriods" "i" ++ [.comma,.word "dayPeriod",.plus,
      str " must be preceded by ",.plus,.word "prevDayPeriod",.rp,.semi,.rc]) ts
  take (same ++ [.word "transitionCount",.comma,.word "expectedDayPeriods",.dot,
    .word "length",.comma,str "dayPeriods must be contiguous",.rp,.semi]) ts

def numericHelper : Words :=
  [.word "function",.word "assertPartsNumeric",.lp,.word "parts",.comma,.word "hour",
    .comma,.word "expected",.comma,.word "message",.rp,.lc] ++
  test [.word "parts",.dot,.word "length"] [.number 3] "length should be 3, " ++
  test (value 0 "value") [.word "hour"] "hour part value. " ++
  test (value 0 "type") [str "hour"] "hour part type. " ++
  test (value 1 "value") [str " "] "literal part value. " ++
  test (value 1 "type") [str "literal"] "literal part type. " ++
  test (value 2 "value") [.word "expected"] "expected part value. " ++
  test (value 2 "type") [str "dayPeriod"] "expected part type. " ++ [.rc]

def remainder : Words := [.lp,.lp,.word "h",.word "%",.number 12,.rp,.word "||",.number 12,.rp]

def last (parts : Bool) : Words :=
  (if parts then [.word "assertPartsNumeric",.lp] else same) ++
  [.word "numericFormatter",.dot,.word (if parts then "formatToParts" else "format"),.lp] ++
  indexed "inputs" ++ [.rp,.comma] ++
  (if parts then [.word "String"] ++ remainder ++ [.comma]
   else remainder ++ [.plus,str " ",.plus]) ++
  indexed "observedDayPeriods" ++ [.comma,str "numeric hour must precede dayPeriod",.rp,.semi,.rc]

def parse (ts : Tokens) : Option Program := do
  let (labels,ts) ← five ts
  let ts ← inputs ts
  let (w,ts) ← formatter false ts
  let (parts,ts) ← gather ts
  let ts ← relative ts
  let ts ← transition ts
  let (n,ts) ← formatter true ts
  let ts ← take (if parts then numericHelper else []) ts
  let ts ← loop ts
  let [] ← take (last parts) ts | none
  return ⟨labels,w,n,parts⟩
end JsProof.Test262.IntlDayPeriod
