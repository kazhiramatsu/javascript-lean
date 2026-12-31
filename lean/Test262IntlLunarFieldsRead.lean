import Test262IntlLunarFieldsSyntax
import ObjectIntlLunarFieldsRun

/-!
Check every constructor, arrow, assertion and argument. The range
helper requests each side explicitly. Reject swaps between its two
closures, case-changing keys, wrong source tags and missing calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarFields
open Values (Text Number)
open Objects


open Intl.LunarFields (Fields Input Year Query Calendar)
open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)

abbrev Program := Intl.LunarFields.Program

def args (range : Bool) : List Lexeme :=
  if range then [.lp,.word "isoString1",.comma,.word "isoString2",.comma,.word "expectedComponents1",.comma,
      .word "expectedComponents2",.rp,.lc,.word "const",.word "date1",.eq,.word "new",
      .word "Date",.lp,.word "isoString1",.rp,.semi,.word "const",.word "date2",.eq,.word "new",
      .word "Date",.lp,.word "isoString2",.rp,.semi]
  else [.lp,.word "isoString",.comma,.word "expectedComponents",.rp,.lc,.word "const",.word "date",.eq,
      .word "new",.word "Date",.lp,.word "isoString",.rp,.semi]

def invoke (range : Bool) : List Lexeme :=
  if range then [.word "formatRangeToParts",.lp,.word "date1",.comma,.word "date2",.rp,.semi,.word "function",
      .word "findAll",.lp,.word "list",.comma,.word "sourceVal",.comma,.word "isoString",.rp,.lc]
  else [.word "formatToParts",.lp,.word "date",.rp,.semi]

def loopHead : List Lexeme :=
  [.word "for",.lp,.word "let",.lb,.word "expectedType",.comma,.word "expectedValue",.rb,
    .word "of",.word "Object",.dot,.word "entries",.lp]

def callback (range : Bool) : List Lexeme :=
  if range then [.word "list",.rp,.rp,.lc,.word "const",.word "part",.eq,.word "actualComponents",.dot,
      .word "find",.lp,.lp,.lc,.word "type",.comma,.word "source",.rc,.rp]
  else [.word "expectedComponents",.rp,.rp,.lc,.word "const",.word "part",.eq,.word "actualComponents",
      .dot,.word "find",.lp,.lp,.lc,.word "type",.rc,.rp]

def report : List Lexeme :=
  [.word "const",.word "contextMessage",.eq,.word context,.semi,.word "assert",.dot,
      .word "notSameValue",.lp,.word "part",.comma,.word "undefined",.comma,.word missing,.rp,
      .semi,.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "part",.dot,
      .word "value",.comma,.str (ascii "string"),.comma,.word badType,.rp,.semi,
      .word "assert",.lp,.word "part",.dot,.word "value",.same,.word "String",.lp,
      .word "expectedValue",.rp,.word "||",.word "part",.dot,.word "value",.same,
      .word "String",.lp,.word "expectedValue",.rp,.dot,.word "padStart",.lp,.number 2,.comma,
      .str (ascii "0"),.rp,.comma,.word unexpected,.rp,.semi,.rc]

def helper (range : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take (args range) ts
  let t ← take [.word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
      .word locale,.comma,.lc,.word "timeZone",.colon,.str (ascii "UTC"),.rc,.rp,.semi,
      .word "const",.word "actualComponents",.eq,.word "formatter",.dot] t
  let t ← take (invoke range) t
  let t ← take loopHead t
  let t ← arrow (← take (callback range) t)
  let t ← take [.word "type",.same,.word "expectedType"] t
  let t ← if range then take [.both,.word "source",.word "==",.word "sourceVal"] t else some t
  let t ← take report (← take [.rp,.semi] t)
  if range then take [.rc,.word "findAll",.lp,.word "expectedComponents1",.comma,.str (ascii "startRange"),.comma,
      .word "isoString1",.rp,.semi,.word "findAll",.lp,.word "expectedComponents2",.comma,
      .str (ascii "endRange"),.comma,.word "isoString2",.rp,.semi,.rc] t
  else take [.rc] t

def parse (ts : Tokens) : Option Program := do
  let (c,t) ← calendar (← take [.word "const",.word "calendar",.eq] ts)
  let t ← take [.semi] t
  let (offset,t) ← match t with
    | ⟨.word "const",_⟩::more => do
      let rest ← take [.word "dangiYearOffset",.eq,.word "new",.word "Temporal",.dot,.word "PlainDate",.lp,.number 1,
      .comma,.number 1,.comma,.number 1,.comma,.word "calendar",.rp,.dot,.word "year",.semi] more
      some (true,rest)
    | _ => some (false,t)
  let ⟨.word "function",_⟩::⟨.word name,_⟩::t := t | none
  let range := decide (name = "compareFormatRangeToPartsSnapshot")
  guard (fn range = .word name)
  guard (offset = (decide (c = .dangi) && !range))
  let t ← helper range t
  let (a,t) ← call range t
  let (b,t) ← call range t
  if range then
    let [] := t | none
    return ⟨c,true,[a,b]⟩
  else
    let (d,[]) ← call false t | none
    return ⟨c,false,[a,b,d]⟩

def verify := Intl.LunarFields.verify
def Passed := Intl.LunarFields.Passed
theorem verified {extra p} (h : verify extra p = true) : Passed extra p := Intl.LunarFields.verified h
end JsProof.Test262.IntlLunarFields
