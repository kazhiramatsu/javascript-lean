import Test262TemporalMonthCapTables

/-!
Check every argument position, the mode of each call and every
template span. The numeric month branch consumes its own literal year.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take arrow string)
open TemporalMerge.Parser (monthCode unsigned)

abbrev Words := List Runtime.Lexeme

def mark (s : String) : Runtime.Lexeme := .word (TemporalInfinity.mark s)

def selectCode (extra : Bool) : Runtime.Lexeme :=
  if extra then .str (ascii "M13") else .word "monthCode"

def bag (extra : Bool) (day : Words) : Words :=
  [.word "calendar",.comma,.word "monthCode"] ++
    (if extra then [.colon,selectCode true] else []) ++ [.comma,.word "day"] ++
    (if day.isEmpty then [] else [.colon] ++ day)

def invoke (fields : Words) (mode : Mode) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Temporal",.dot,.word "PlainMonthDay",.dot,.word "from",.lp,.lc] ts
  let t ← take [.rc] (← take fields t)
  take [.rp,.semi] (← TemporalMonthBound.options mode t)

def declareCall (mutable : Bool) (id : String) (fs : Words) (mode : Mode)
    (ts : Tokens) : Option Tokens := do
  let decl := if mutable then "let" else "const"
  invoke fs mode (← take [.word decl,.word id,.eq] ts)

def helper (extra : Bool) (id : String) (day message : Runtime.Lexeme) (ref : Words)
    (ts : Tokens) : Option Tokens := do
  let t ← take [.word "TemporalHelpers",.dot,.word "assertPlainMonthDay",.lp,
    .word id,.comma,selectCode extra,.comma,day,.comma,message] ts
  take [.rp,.semi] (← take ref t)

def rejectOver (extra : Bool) (day msg : Words) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let t ← invoke (bag extra day) .reject (← take [.lc] (← arrow t))
  take [.rp,.semi] (← take msg (← take [.rc] t))

def compare (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp,
    .word "constrain",.dot,.word "equals",.lp,.word "pmd",.rp,.comma,.word "true",.rp,.semi] ts

def western (ts : Tokens) : Option (Kind × Tokens) := do
  let t ← take [.word "for",.lp,.word "const",.lc,.word "month",.comma,.word "monthCode",
    .comma,.word "daysInMonth",.rc,.word "of",.word "TemporalHelpers",.dot,
    .word "ISOMonths",.rp,.lc] ts
  let t ← declareCall false "pmd" (bag false [.number 1]) .implicit t
  let t ← helper false "pmd" (.number 1) (mark "monthCode ${monthCode} should be preserved") [] t
  let t ← take [.word "const",.word "pmdMonth",.eq,.word "Temporal",.dot,.word "PlainMonthDay",
    .dot,.word "from",.lp,.lc,.word "calendar",.comma,.word "year",.colon] t
  let (y,t) ← unsigned t
  let t ← take [.comma,.word "month",.comma,.word "day",.colon,.number 1,.rc,.rp,.semi] t
  let t ← helper false "pmdMonth" (.number 1)
    (mark "Equivalent monthCode ${monthCode} and month ${month} are resolved to the same PlainMonthDay") [] t
  let d := Runtime.Lexeme.word "daysInMonth"
  let high := [d,.plus,.number 1]
  let t ← declareCall false "pmdMax" (bag false [d]) .implicit t
  let t ← helper false "pmdMax" d (mark "${monthCode} with day ${daysInMonth} should be valid") [] t
  let t ← declareCall false "constrained" (bag false high) .constrain t
  let t ← helper false "constrained" d
    (mark "day ${daysInMonth + 1} should be constrained to ${daysInMonth} for ${monthCode}") [] t
  let t ← rejectOver false high [.comma,mark "${monthCode} with day ${daysInMonth + 1} should throw with reject overflow"] t
  return (.western y,← take [.rc] t)

end JsProof.Test262.TemporalMonthCap
