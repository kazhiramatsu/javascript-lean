import Test262IntlNamedZoneRows

/-!
Only ordinary array forEach and for-of loops with these complete
bodies are accepted. Their assertion forms differ, including the
absence of any resolvedOptions call inside the rejection thunks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNamedZone
open Values (Text Number)
open Objects


open Intl.NamedZone
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)

open IntlDateFraction (take arrow)

def allocateGerman := take [.word "var",.word "format",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,.lb,
    .str (ascii "de-de"),.rb,.comma,.lc,.word "timeZone",.colon,.word "name",.rc,.rp,.semi]
def caught := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma]

def germanLoop (f : Form) (ts : Tokens) : Option Tokens := do
  let t ← take [.word (label f),.dot,.word "forEach",.lp,.word "function",.lp,.word "name",.rp,.lc] ts
  let t ← if f = .bad then do
    let t ← take [.word "function",.lp,.rp,.lc] (← caught t)
    let t ← allocateGerman t
    take [.rc,.comma,.str (ascii "Invalid time zone name "),.plus,.word "name",.plus,
      .str (ascii " was not rejected."),.rp,.semi] t
    else do
      let t ← allocateGerman t
      let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "format",.dot,.word "resolvedOptions",.lp,.rp,
        .dot,.word "timeZone",.comma,.word "name",.dot,.word "toUpperCase",.lp,.rp,.comma] t
      take [.str (ascii "Time zone name "),.plus,.word "name",.plus,
        .str (ascii " was not correctly accepted."),.rp,.semi] t
  take [.rc,.rp,.semi] t

def oldLoop (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "let",.word "timeZone",.word "of",.word "invalidTimeZones",.rp,.lc] ts
  let t ← arrow (← take [.lp,.rp] (← caught t))
  let t ← take [.lc,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,.word "undefined",.comma,.lc,
    .word "timeZone",.rc,.rp,.semi,.rc] t
  take [.comma,.str (ascii "Time zone: "),.plus,.word "timeZone",.rp,.semi,.rc] t

def namedLoop (f : Form) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "const"] ts
  let t ← if f = .links then take [.lb,.word "timeZone",.comma,.word "linkTarget",.rb] t
    else take [.word "timeZone"] t
  let t ← take [.word "of",.word (label f),.rp,.lc] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.lb,.rb,.comma,.lc,.word "timeZone",.rc,.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,
    .word "timeZone",.comma,.word "timeZone",.comma] t
  let t ← take [.str (ascii "Time zone name "),.plus,.word "timeZone",.plus] t
  let t ← if f = .links then take [.str (ascii " should be preserved and not canonicalized to "),
    .plus,.word "linkTarget"] t
    else take [.str (ascii " should be preserved and not canonicalized to 'UTC'")] t
  take [.rp,.semi,.rc] t

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← rows ts
  let [] ← (match p.form with
    | .bad | .utc => germanLoop p.form t
    | .legacy => oldLoop t
    | .links | .etc => namedLoop p.form t) | none
  return p
end JsProof.Test262.IntlNamedZone
