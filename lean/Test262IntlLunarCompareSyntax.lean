import ObjectIntlOptions
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut
import ObjectTemporalCivilYear

/-!
Recognize only the fixed templates and the given Hebrew aliases. The
arrow token must not be separated by a line terminator from its parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarCompare
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)

open Temporal.Civil (System)

abbrev Tokens := Runtime.Tokens

structure Program where
  lunar : Bool
  bound : Nat
  calendars : List System
  first : Nat
  last : Nat
  deriving Repr, Lean.ToExpr

def numYear := "`Formatter should return numeric year for ${date}: ${yearPart.value}`"
def numMonth := "`Formatter should return numeric month for ${date}: ${monthPart.value}`"
def numDay := "`Formatter should return numeric day for ${date}: ${dayPart.value}`"
def parseMonth := "`Formatter should return month with numeric part for ${date}: ${monthPart.value}`"
def regular := "`M${String(month).padStart(2, \"0\")}`"
def leap := "`M${String(monthNumberPart).padStart(2, \"0\")}L`"
def msgYear := "`date = ${date}, year`"
def msgMonth := "`date = ${date}, month`"
def msgMonthCode := "`date = ${date}, monthCode`"
def msgDay := "`date = ${date}, day`"

def template (xs : List Char) :=
  IntlDateFraction.extra numYear xs <|>
  IntlDateFraction.extra numMonth xs <|>
  IntlDateFraction.extra numDay xs <|>
  IntlDateFraction.extra parseMonth xs <|>
  IntlDateFraction.extra regular xs <|>
  IntlDateFraction.extra leap xs <|>
  IntlDateFraction.extra msgYear xs <|>
  IntlDateFraction.extra msgMonth xs <|>
  IntlDateFraction.extra msgMonthCode xs <|>
  IntlDateFraction.extra msgDay xs

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '`',_ => template (c::cs)
  | '>', '='::rest => some (.symbol (.word ">="),rest)
  | '<', '='::rest => some (.symbol (.word "<="),rest)
  | '-', '-'::rest => some (.symbol (.word "--"),rest)
  | '+', '+'::rest => some (.symbol (.word "++"),rest)
  | '|', '|'::rest => some (.symbol (.word "||"),rest)
  | '?', '?'::rest => some (.symbol (.word "??"),rest)
  | _,_ => Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def number : Reader Nat
  | ⟨.number x,_⟩::t => some (x,t)
  | _ => none

def names : List Lexeme :=
  [.word "const",.word "hebrewMonthCodes",.eq,.lc,.word "Tishri",.colon,.str (ascii "M01"),.comma,
     .word "Heshvan",.colon,.str (ascii "M02"),.comma,.word "Kislev",.colon,.str (ascii "M03"),
     .comma,.word "Tevet",.colon,.str (ascii "M04"),.comma,.word "Shevat",.colon,
     .str (ascii "M05"),.comma,.str (ascii "Adar I"),.colon,.str (ascii "M05L"),.comma,
     .word "Adar",.colon,.str (ascii "M06"),.comma,.str (ascii "Adar II"),.colon,
     .str (ascii "M06"),.comma,.word "Nisan",.colon,.str (ascii "M07"),.comma,.word "Iyar",
     .colon,.str (ascii "M08"),.comma,.word "Sivan",.colon,.str (ascii "M09"),.comma,
     .word "Tamuz",.colon,.str (ascii "M10"),.comma,.word "Av",.colon,.str (ascii "M11"),.comma,
     .word "Elul",.colon,.str (ascii "M12"),.comma,.rc,.semi]

def helperName (l : Bool) : Lexeme :=
  .word (if l then "toFieldsLunisolar" else "toFields")

def find (part : String) (kind : String) (also : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word part,.eq,.word "parts",.dot,.word "find",.lp,
    .lp,.lc,.word "type",.rc,.rp] ts
  let t ← take [.word "type",.same,.str (ascii kind)] (← arrow t)
  let t ← if also then take [.word "||",.word "type",.same,.str (ascii "relatedYear")] t else some t
  take [.rp,.semi] t

def fields (l : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",helperName l] ts
  let t ← take [.lp,.word "dtf",.comma,.word "date",.rp,.lc,.word "const",.lc,.word "epochMilliseconds",.rc,.eq,
     .word "date",.dot,.word "withCalendar",.lp,.str (ascii "iso8601"),.rp,.dot,
     .word "toZonedDateTime",.lp,.str (ascii "UTC"),.rp,.semi,.word "const",.word "parts",.eq,
     .word "dtf",.dot,.word "formatToParts",.lp,.word "epochMilliseconds",.rp,.semi] t
  let t ← find "yearPart" "year" l t
  let t ← find "monthPart" "month" false t
  let t ← find "dayPart" "day" false t
  take [.word "const",.word "year",.eq,.plus,.word "yearPart",.dot,.word "value",.semi] t
end JsProof.Test262.IntlLunarCompare
