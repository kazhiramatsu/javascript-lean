import Test262IntlDayPeriodLex

/-!
Read all five expected labels as data. Check the exact Date call,
ordered writes, first formatter variant and parts-only help function.
The two filters and both compareArray calls are required.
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

def five (ts : Tokens) : Option (List Text × Tokens) := do
  let ts ← take [.word "var",.word "expectedDayPeriods",.eq,.lb] ts
  let ⟨.str a,_⟩::⟨.comma,_⟩::⟨.str b,_⟩::⟨.comma,_⟩::⟨.str c,_⟩::
      ⟨.comma,_⟩::⟨.str d,_⟩::⟨.comma,_⟩::⟨.str e,_⟩::ts := ts | none
  let ts ← take [.rb,.semi] ts
  return ([a,b,c,d,e],ts)

def array (name : String) : Words := [.word "var",.word name,.eq,.lb,.rb,.semi]
def inputs (ts : Tokens) : Option Tokens := do
  let ts ← take (array "inputs") ts
  let ts ← loop ts
  take [.word "inputs",.dot,.word "push",.lp,.word "new",.word "Date",.lp,
    .number 2017,.comma,.number 11,.comma,.number 12,.comma,.word "h",.comma,
    .number 0,.comma,.number 0,.comma,.number 0,.rp,.rp,.semi,.rc] ts

def test (left right : Words) (msg : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ left ++ [.comma] ++ right ++
    [.comma,.word (diagnostic msg),.rp,.semi]

def value (i : Nat) (k : String) : Words :=
  [.word "parts",.lb,.number i,.rb,.dot,.word k]

def helper : Words :=
  [.word "function",.word "assertParts",.lp,.word "parts",.comma,.word "message",.rp,.lc] ++
    test [.word "parts",.dot,.word "length"] [.number 1] "length should be 1, " ++
    test (value 0 "type") [str "dayPeriod"] "part type is dayPeriod. " ++ [.rc]

def indexed (k : String) : Words := [.word k,.lb,.word "h",.rb]

def first (parts : Bool) : Words :=
  if parts then
    [.word "var",.word "parts",.eq,.word "formatter",.dot,.word "formatToParts",.lp] ++
      indexed "inputs" ++ [.rp,.semi,.word "assertParts",.lp,.word "parts",.comma,
        str "dayPeriod-only formatting for ",.plus] ++ indexed "inputs" ++
      [.rp,.semi,.word "var",.word "dayPeriod",.eq] ++ value 0 "value" ++ [.semi]
  else
    [.word "var",.word "dayPeriod",.eq,.word "formatter",.dot,.word "format",.lp] ++
      indexed "inputs" ++ [.rp,.semi]

def push (name : String) : Words := [.word name,.dot,.word "push",.lp,.word "dayPeriod",.rp,.semi]
def find : Words := [.dot,.word "indexOf",.lp,.word "dayPeriod",.rp]
def absent : Words := find ++ [.same,.minus,.number 1]

def compare (name message : String) : Words :=
  [.word "assert",.dot,.word "compareArray",.lp,.word name,.comma,.lb,.rb,.comma,
    str message,.plus,.word name,.dot,.word "join",.lp,.rp,.rp,.semi]

def gather (ts : Tokens) : Option (Bool × Tokens) := do
  let parts := ts.head?.any fun t => decide (t.lexeme = .word "function")
  let ts ← take (if parts then helper else []) ts
  let ts ← take (array "observedDayPeriods" ++ array "unexpectedDayPeriods") ts
  let ts ← loop ts
  let ts ← take (first parts ++ push "observedDayPeriods" ++
    [.word "if",.lp,.word "expectedDayPeriods"] ++ absent ++ [.rp,.lc] ++
    push "unexpectedDayPeriods" ++ [.rc,.rc]) ts
  let ts ← take [.word "var",.word "unusedDayPeriods",.eq,.word "expectedDayPeriods",
    .dot,.word "filter",.lp,.word "function",.lp,.word "dayPeriod",.rp,.lc,.word "return"] ts
  let ts ← noLine (.word "observedDayPeriods") ts
  let ts ← take (absent ++ [.semi,.rc,.rp,.semi] ++
    compare "unexpectedDayPeriods" "unexpected dayPeriods: " ++
    compare "unusedDayPeriods" "unused dayPeriods: ") ts
  return (parts,ts)
end JsProof.Test262.IntlDayPeriod
