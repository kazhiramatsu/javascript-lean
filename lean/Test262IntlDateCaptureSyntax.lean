import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax
import ObjectIntlDateCaptureRun

/-!
Keep descriptor attributes exact and use distinct fields for the ordinary,
inherited and hidden tables, and for the two resolved value assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCapture
open Values (Text Number)
open Objects


open Intl.DateCapture
open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (take Reader)

abbrev Tokens := Runtime.Tokens

def message (s : String) := "`${description}: " ++ s ++ "`"

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '?' then some (.symbol (.word "?"),cs) else
  if c = '`' then
    IntlDateFraction.extra (message "month option") (c::cs) <|>
    IntlDateFraction.extra (message "day option") (c::cs) <|>
    IntlDateFraction.extra (message "formatting a PlainDate") (c::cs)
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Program where
  | bound (iso : Text)
  | bags (date : Dates.Parts) (base label parent hidden : Request)
  deriving Repr,Lean.ToExpr

def number : Reader Int
  | ⟨.number n,_⟩::t => some (Int.ofNat n,t)
  | _ => none

def text : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def monthDay (hidden : Bool) (ts : Tokens) : Option (Request × Tokens) := do
  let init := if hidden then [.lc,.word "value",.colon] else []
  let finish := if hidden then [.comma,.word "enumerable",.colon,.word "false",.rc] else []
  let (m,t) ← text (← take ([.lc,.word "month",.colon] ++ init) ts)
  let (d,t) ← text (← take (finish ++ [.comma,.word "day",.colon] ++ init) t)
  return (⟨m,d⟩,← take (finish ++ (if hidden then [.comma] else []) ++ [.rc]) t)

def equal (prop : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (x,t) ← text (← take [.word "assert",.dot,.word "sameValue",.lp,.word "resolved",.dot,
    .word prop,.comma] ts)
  return (x,← take [.comma,.word (message (prop ++ " option")),.rp,.semi] t)

def readBags (ts : Tokens) : Option Program := do
  let (y,t) ← number (← take [.word "const",.word "date",.eq,.word "new",.word "Date",.lp,
    .word "Date",.dot,.word "UTC",.lp] ts)
  let (m,t) ← number (← take [.comma] t)
  let (d,t) ← number (← take [.comma] t)
  let create : List Lexeme := [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma]
  let (base,t) ← monthDay false (← take ([.rp,.rp,.semi,.word "const",.word "expected",.eq] ++ create) t)
  let fn := Lexeme.word "assertMonthLongDayNumeric"
  let t ← take ([.rp,.dot,.word "format",.lp,.word "date",.rp,.semi,.word "function",fn,.lp,
    .word "options",.comma,.word "description",.rp,.lc,.word "const",.word "formatter",.eq] ++ create) t
  let t ← take [.word "options",.rp,.semi,.word "const",.word "resolved",.eq,.word "formatter",
    .dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let (a,t) ← equal "month" t
  let (b,t) ← equal "day" t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "formatter",.dot,.word "format",.lp,
    .word "date",.rp,.comma,.word "expected",.comma,.word (message "formatting a PlainDate"),
    .rp,.semi,.rc] t
  let (parent,t) ← monthDay false (← take [fn,.lp,.word "Object",.dot,.word "create",.lp] t)
  let (hidden,t) ← monthDay true (← take [.rp,.comma,.str (ascii "inherited options"),.rp,.semi,
    fn,.lp,.word "Object",.dot,.word "defineProperties",.lp,.lc,.rc,.comma] t)
  let [] ← take [.rp,.comma,.str (ascii "non-enumerable options"),.rp,.semi] t | none
  return .bags ⟨y,m,d,0,0,0,0⟩ base ⟨a,b⟩ parent hidden
end JsProof.Test262.IntlDateCapture
