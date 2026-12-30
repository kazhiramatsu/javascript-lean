import Test262IntlCatalogDisplayLex

/-!
Bind all option keys and template substitutions. Calendar queries
use a one-way helper assertion, currency queries check both branches.
The triple loop must pass the original variables in the same order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogDisplay
open Values Objects


open IntlNumeral.Read (Words template)
open IntlCatalogEntry.Read (introFor interpolation inclusion)
open Intl.Options (ascii)
open PromiseMethod (take)

namespace Read

def guardMessage (k : Group) (positive : Bool) : Words :=
  let msg := if positive then " supported but not returned by supportedValuesOf"
    else " not supported but returned by supportedValuesOf"
  let neg : Words := if positive then [] else [.bang]
  [.word "assert",.lp] ++ neg ++ inclusion k ++
    [.comma,template (interpolation k ++ msg),.rp,.semi]

def both (k : Group) : Words :=
  guardMessage k true ++ [.rc,.word "else",.lc] ++ guardMessage k false ++ [.rc]

def observe (k : Group) : Words :=
  [.word "typeof",.word "obj",.dot,.word "of",.lp,.word k.name,.rp]

def display (k : Group) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "obj",.eq,.word "new",.word "Intl",.dot,.word "DisplayNames",
    .lp,.str (ascii "en"),.comma,.lc,.word "type",.colon,.str (ascii k.name),
    .comma,.word "fallback",.colon,.str (ascii "none"),.rc,.rp,.semi] ts
  let t ← take (introFor k "let" ++ [.word k.array,.rp,.lc]) t
  let msg := interpolation k ++ " is supported by DisplayNames"
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ observe k ++
    [.comma,.str (ascii "string"),.comma,template msg,.rp,.semi,.rc]) t

def calendar (ts : Tokens) : Option Tokens := do
  let t ← display .calendars ts
  let t ← take (introFor .calendars "let" ++ [.word "allCalendars",.lp,.rp,.rp,.lc]) t
  let t ← take ([.word "if",.lp] ++ observe .calendars ++
    [.word "!==",.str (ascii "string"),.rp,.lc]) t
  take (guardMessage .calendars false ++ [.rc,.rc]) t

def bound (name : String) : Words :=
  [.word "for",.lp,.word "let",.word name,.eq,.word "#0x41",.semi,.word name,.word "<=",
    .word "#0x5A",.semi,.increment,.word name,.rp,.lc]

def currency (ts : Tokens) : Option Tokens := do
  let t ← display .currencies ts
  let t ← take (bound "i" ++ bound "j" ++ bound "k") t
  let t ← take [.word "let",.word "currency",.eq,.word "String",.dot,.word "fromCharCode",.lp,
    .word "i",.comma,.word "j",.comma,.word "k",.rp,.semi] t
  let t ← take ([.word "if",.lp] ++ observe .currencies ++ [.same,.str (ascii "string"),.rp,.lc]) t
  take (both .currencies ++ [.rc,.rc,.rc]) t
end Read
end JsProof.Test262.IntlCatalogDisplay
