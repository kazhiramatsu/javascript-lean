import Test262IntlCivilEraSyntax

/-!
Keep all iterations, including the expected but unreachable native suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCivilEra
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)
open Temporal.Civil (System)
open Intl.CivilEra (Group Year)

def build (e : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
      .str (ascii "en"),.comma,.lc,.word "calendar"] ts
  let t ← if e then take [.colon,.str (ascii "ethiopic")] t else some t
  take [.comma,.word "era",.colon,.str (ascii "long"),.comma,.word "year",.colon,.str (ascii "numeric"),
      .comma,.rc,.rp,.semi] t

def body (e : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "const",.word "date",.eq,.word "NewDate",.lp,.word "isoYear",.comma,.number 5,
      .comma,.number 15,.rp,.semi,.word "const",.word "parts",.eq,.word "formatter",.dot,
      .word "formatToParts",.lp,.word "date",.rp,.semi,.word "const",.word "eraPart",.eq,
      .word "parts",.dot,.word "find",.lp,.lp,.lc,.word "type",.rc,.rp] ts
  let t ← take [.word "type",.same,.str (ascii "era"),.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,
      .word "eraPart",.comma,.word "undefined",.comma,.word (era e),.rp,.semi,.word "assert",.dot,
      .word "sameValue",.lp,.word "typeof",.word "eraPart",.dot,.word "value",.comma,
      .str (ascii "string"),.comma,.word (normal e),.rp,.semi,.word "assert",.lp,.word "eraPart",
      .dot,.word "value",.dot,.word "length",.word ">",.number 0,.comma,.word (lengthy e),
      .rp,.semi,.word "eras",.dot,.word "push",.lp,.word "eraPart",.dot,.word "value",.rp,.semi,
      .word "const",.word "format",.eq,.word "formatter",.dot,.word "format",.lp,.word "date",
      .rp,.semi,.word "assert",.lp,.word "format",.dot,.word "includes",.lp,.word "eraPart",.dot,
      .word "value",.rp,.comma,.word includes,.rp,.semi,.word "const",.word "yearPart",.eq,
      .word "parts",.dot,.word "find",.lp,.lp,.lc,.word "type",.rc,.rp] (← arrow t)
  take [.word "type",.same,.str (ascii "year"),.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,
      .word "yearPart",.comma,.word "undefined",.comma,.word (year e),.rp,.semi,.rc] (← arrow t)

def startEras : List Lexeme := [.word "const",.word "eras",.eq,.lb,.rb,.semi,.word "for",.lp,.word "const",.word "isoYear",
      .word "of"]

def labelled (many : Bool) (ts : Tokens) : Option (List Group × Tokens) := do
  let title := if many then "multipleEraTests" else "singleEraTests"
  let (gs,t) ← groups 6 (← take [.word "const",.word title,.eq,.lb] ts)
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "calendar",.comma,.word "isoYears",.rb,.word "of",
      .word title,.rp,.lc] t
  let t ← take startEras (← build false t)
  let t ← body false (← take [.word "isoYears"] t)
  if many then return (gs, ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "Set",.lp,.word "eras",.rp,.dot,
      .word "size",.comma,.word "eras",.dot,.word "length",.comma,.word distinct,.rp,.semi,
      .rc] t)
  else return (gs, ← take [.word "assert",.dot,.word "sameValue",.lp,.word "eras",.lb,.number 0,.rb,.comma,.word "eras",
      .lb,.number 1,.rb,.comma,.word same,.rp,.semi,.rc] t)

def middle (ts : Tokens) : Option (List Year × Tokens) := do
  let t ← take startEras (← build true (← take [.lc] ts))
  let (ys,t) ← dates 3 (← take [.lb] t)
  let t ← body true t
  return (ys,← take [.word "assert",.dot,.word "sameValue",.lp,.word "eras",.lb,.number 0,.rb,.comma,.word "eras",
      .lb,.number 1,.rb,.comma,
      .str (ascii "Ethiopic AA era for both positive and negative years"),.rp,.semi,
      .word "assert",.dot,.word "notSameValue",.lp,.word "eras",.lb,.number 0,.rb,.comma,
      .word "eras",.lb,.number 2,.rb,.comma,.str (ascii "Ethiopic AA and AM eras are distinct"),
      .rp,.semi,.rc] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "NewDate",.lp,.word "year",.comma,.word "month",.comma,.word "day",.rp,
      .lc,.word "let",.word "date",.eq,.word "new",.word "Date",.lp,.number 0,.rp,.semi,
      .word "date",.dot,.word "setFullYear",.lp,.word "year",.comma,.word "month",.comma,
      .word "day",.rp,.semi,.word "date",.dot,.word "setHours",.lp,.number 0,.comma,.number 0,
      .comma,.number 0,.comma,.number 0,.rp,.semi,.word "return",.word "date",.semi,.rc] ts
  let (m,t) ← labelled true t
  let (e,t) ← middle t
  let (s,t) ← labelled false t
  let (first,t) ← calendar (← take [.word "const",.word "noEraTests",.eq,.lb] t)
  let (second,t) ← calendar (← take [.comma] t)
  let t ← build false (← take [.comma,.rb,.semi,.word "for",.lp,.word "const",.word "calendar",.word "of",.word "noEraTests",
      .rp,.lc] t)
  let t ← take [.word "const",.word "date",.eq,.word "NewDate",.lp,.number 2025,.comma,.number 5,.comma,
      .number 15,.rp,.semi,.word "const",.word "parts",.eq,.word "formatter",.dot,
      .word "formatToParts",.lp,.word "date",.rp,.semi,.word "const",.word "eraPart",.eq,
      .word "parts",.dot,.word "find",.lp,.lp,.lc,.word "type",.rc,.rp] t
  let [] ← take [.word "type",.same,.str (ascii "era"),.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
      .word "eraPart",.comma,.word "undefined",.comma,.word absent,.rp,.semi,.rc] (← arrow t) | none
  return ⟨m,e,s,[first,second]⟩

def verify := Intl.CivilEra.verify
def Passed := Intl.CivilEra.Passed
theorem verified {p} (ok : verify p = true) : Passed p := Intl.CivilEra.verified ok
end JsProof.Test262.IntlCivilEra
