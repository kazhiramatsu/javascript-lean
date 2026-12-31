import Test262IntlZoneClockSyntax
import ObjectIntlZoneClockRun

/-!
Both loops consume the full object literal and the callback body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlZoneClock
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open Intl.ZoneClock (Row Check)
open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (take arrow Reader)

abbrev Program := Intl.ZoneClock.Program

def named (ts : Tokens) : Option Program := do
  let (table,t) ← rows false 32 4 (← take [.word "let",.word "offsetTimeZones",.eq,.lc] ts)
  let (iso,t) ← date (← take [.semi] t)
  let t ← entries "offsetTimeZones" "offsetZone" "gmtZone" t
  let t ← take (format "offsetDf" "offsetZone" ++ format "gmtDf" "gmtZone") t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "offsetDf",.dot,.word "format",
    .lp,.word "date",.rp,.comma,.word "gmtDf",.dot,.word "format",.lp,.word "date",.rp,.comma,
    .word same,.rp,.semi,.rc,.rp,.semi] t | none
  return ⟨iso,table⟩

def parts (ts : Tokens) : Option Program := do
  let (iso,t) ← date ts
  let (table,t) ← rows true 32 4 (← take [.word "let",.word "tests",.eq,.lc] t)
  let t ← entries "tests" "timeZone" "expected" (← take [.semi] t)
  let t ← take [.word "let",.word "df",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.str (ascii "en"),.comma,.lc,.word "timeZone",.comma,.word "timeStyle",.colon,
    .str (ascii "short"),.rc,.rp,.semi,.word "let",.word "res",.eq,.word "df",.dot,
    .word "formatToParts",.lp,.word "date",.rp,.semi] t
  let t ← filter "minute" (← filter "hour" t)
  let [] ← take (claim "hour" ++ claim "minute" ++ [.rc,.rp,.semi]) t | none
  return ⟨iso,table⟩

def parse (ts : Tokens) := named ts <|> parts ts
def verify := Intl.ZoneClock.correct
def Passed := Intl.ZoneClock.Passed

theorem verified {p} (ok : verify p = true) : Passed p := Intl.ZoneClock.passed ok
end JsProof.Test262.IntlZoneClock
