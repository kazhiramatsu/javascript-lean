import Test262IntlDateCaptureSyntax

/-!
Retain the ISO spelling and every use of each loop variable. No method call
or argument written after the two assertions is silently discarded.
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

def callback (xs name : String) : List Lexeme :=
  [.word xs,.dot,.word "forEach",.lp,.word "function",.lp,.word name,.rp,.lc]

def tag : Locale → List Lexeme
  | none => [.word "undefined"]
  | some n => [.lb,.str n,.rb]

def readBound (ts : Tokens) : Option Program := do
  let (iso,t) ← text (← take [.word "var",.word "dates",.eq,.lb,.word "new",.word "Date",.lp,
    .rp,.comma,.word "new",.word "Date",.lp,.number 0,.rp,.comma,.word "new",.word "Date",.lp,
    .word "Date",.dot,.word "parse",.lp] ts)
  let t ← take [.rp,.rp,.rb,.semi,.word "var",.word "locales",.eq,.lb] t
  let t ← take (List.flatten ((languages.map tag).intersperse [.comma])) t
  let t ← take [.rb,.semi,.word "var",.word "options",.eq,.lb,.word "undefined",.comma,.lc,
    .word "hour12",.colon,.word "false",.rc,.comma,.lc,.word "month",.colon,.str (ascii "long"),
    .comma,.word "day",.colon,.str (ascii "numeric"),.comma,.word "hour",.colon,
    .str (ascii "2-digit"),.comma,.word "minute",.colon,.str (ascii "2-digit"),.rc,.rb,.semi] t
  let t ← take (callback "locales" "locales" ++ callback "options" "options") t
  let t ← take [.word "var",.word "formatObj",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.word "locales",.comma,.word "options",.rp,.semi,.word "var",.word "formatFunc",.eq,
    .word "formatObj",.dot,.word "format",.semi] t
  let t ← take (callback "dates" "date") t
  let t ← take [.word "var",.word "referenceFormatted",.eq,.word "formatObj",.dot,.word "format",
    .lp,.word "date",.rp,.semi,.word "var",.word "formatted",.eq,.word "formatFunc",.lp,
    .word "date",.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "referenceFormatted",.comma,
    .word "formatted",.comma,.str (ascii "format function produces different result than format method for locales "),
    .plus,.word "locales",.plus,.str (ascii "; options: "),.plus,.lp,.word "options",.word "?",
    .word "JSON",.dot,.word "stringify",.lp,.word "options",.rp,.colon,.word "options",.rp,
    .plus,.str (ascii "."),.rp,.semi] t
  let close : List Lexeme := [.rc,.rp,.semi]
  let [] ← take (close ++ close ++ close) t | none
  return .bound iso

def parse (ts : Tokens) := readBags ts <|> readBound ts

def verify : Program → Bool
  | .bound iso => accepted iso
  | .bags d b l p h => criterion d b l p h

def Passed : Program → Prop
  | .bound iso => Matrix iso
  | .bags d b l p h => Exotic d b l p h

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | bound _ => exact matrix ok
  | bags _ _ _ _ _ => exact exotic ok
end JsProof.Test262.IntlDateCapture
