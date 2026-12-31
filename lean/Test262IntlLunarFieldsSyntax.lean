import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax
import ObjectIntlLunarFieldsPlan

/-!
Read the snapshots independently from calendar lookup. Retain the
expected numbers from the source. The only two identifiers after ==
are a string field and the known string parameter of the local helper.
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

abbrev Tokens := Runtime.Tokens

def locale := "`en-US-u-ca-${calendar}`"
def context := "`${expectedType} component of ${isoString} formatted in ${calendar}`"
def missing := "`${contextMessage} is missing`"
def badType := "`${contextMessage} is not a string`"
def unexpected := "`${contextMessage} has unexpected value`"

def templates (xs : List Char) :=
  IntlDateFraction.extra locale xs <|> IntlDateFraction.extra context xs <|>
  IntlDateFraction.extra missing xs <|> IntlDateFraction.extra badType xs <|>
  IntlDateFraction.extra unexpected xs

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '`',_ => templates (c::cs)
  | '=', '='::'='::rest => some (.symbol .same,rest)
  | '=', '='::rest => some (.symbol (.word "=="),rest)
  | '|', '|'::rest => some (.symbol (.word "||"),rest)
  | _,_ => Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def calendar : Reader Calendar
  | ⟨.str name,_⟩ :: t =>
    if name = ascii "chinese" then some (.chinese,t)
    else if name = ascii "dangi" then some (.dangi,t) else none
  | _ => none

def year : Reader Year
  | ⟨.str s,_⟩ :: t =>
    if s = Year.y19.input then some (.y19,t)
    else if s = Year.y20.input then some (.y20,t)
    else if s = Year.y205.input then some (.y205,t)
    else if s = Year.y21.input then some (.y21,t)
    else none
  | _ => none

def number : Reader Nat
  | ⟨.number n,_⟩ :: t => some (n,t)
  | _ => none

def fields (range : Bool) (ts : Tokens) : Option (Fields × Tokens) := do
  let (y,t) ← number (← take [.comma,.lc,.word "relatedYear",.colon] ts)
  let (m,t) ← number (← take [.comma,.word "month",.colon] t)
  let (d,t) ← number (← take [.comma,.word "day",.colon] t)
  return (⟨y,m,d⟩,← take (if range then [.rc] else [.comma,.rc]) t)

def fn (range : Bool) : Lexeme :=
  .word (if range then "compareFormatRangeToPartsSnapshot" else "compareFormatToPartsSnapshot")

def call (range : Bool) (ts : Tokens) : Option (Query × Tokens) := do
  let (a,t) ← year (← take [fn range,.lp] ts)
  if range then
    let (b,t) ← year (← take [.comma] t)
    let (x,t) ← fields true t
    let (y,t) ← fields true t
    return (.range ⟨a,x⟩ ⟨b,y⟩,← take [.rp,.semi] t)
  else
    let (x,t) ← fields false t
    return (.single ⟨a,x⟩,← take [.rp,.semi] t)
end JsProof.Test262.IntlLunarFields
