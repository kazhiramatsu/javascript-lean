import Test262IntlCatalogDisplayNames
import ObjectIntlCatalogOffsets
import ObjectIntlCatalogCollation

/-!
Read the complete language roster, both nested loops and both
break sites. The separate zone reader checks the actual list of
fixed zone names and the membership assertion's bound identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogDisplay
open Values Objects


open IntlNumeral.Read (Words rows text template)
open IntlCatalogEntry.Read (introFor interpolation inspect start)
open Intl.Options (ascii)
open PromiseMethod (take)
open Intl.Catalogue.Table

namespace Read

def find (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "let",.word "supported",.eq,.word "false",.semi,
    .word "for",.lp,.word "let",.word "locale",.word "of",.word "locales",.rp,.lc] ts
  let t ← take [.word "let",.word "obj",.eq,.word "new",.word "Intl",.dot,.word "Collator",
    .lp,.word "locale",.comma,.lc,.word "collation",.rc,.rp,.semi] t
  take ([.word "if",.lp] ++ inspect .collations ++ [.same,.word "collation",.rp,.lc,
    .word "supported",.eq,.word "true",.semi,.word "break",.semi,.rc,.rc]) t

def collation (ts : Tokens) : Option Tokens := do
  let (ls,t) ← rows text ts.length (← take [.word "const",.word "locales",.eq,.lb] ts)
  guard (ls = locales)
  let t ← find (← take ([.semi] ++ introFor .collations "let" ++ [.word "collations"]) t)
  let msg := interpolation .collations ++ " is supported by Collator"
  let t ← take [.word "assert",.lp,.word "supported",.comma,template msg,.rp,.semi,.rc] t
  let t ← find (← take (introFor .collations "let" ++ [.word "allCollations",.lp,.rp]) t)
  take ([.word "if",.lp,.word "supported",.rp,.lc] ++ both .collations ++ [.rc]) t

def zone (ts : Tokens) : Option Program := do
  let (xs,t) ← rows text ts.length (← take [.word "const",.word "nonContinentalTimeZones",
    .eq,.lb] ts)
  guard (xs = required)
  let t ← take [.semi,.word "const",.word "supportedTimeZones",.eq,.word "Intl",.dot,
    .word "supportedValuesOf",.lp,.str (ascii "timeZone"),.rp,.semi] t
  let t ← take [.word "for",.lp,.word "const",.word "tz",.word "of",
    .word "nonContinentalTimeZones",.rp,.lc] t
  let msg := template "non-continental timezone ${tz} is not supported"
  let [] ← take [.word "assert",.lp,.word "supportedTimeZones",.dot,.word "includes",
    .lp,.word "tz",.rp,.comma,msg,.comma,.rp,.semi,.rc] t | none
  return .zone

def service (ts : Tokens) : Option Program := do
  let (k,t) ← start ts
  match k with
  | .calendars =>
    let [] ← calendar t | none
    return .calendar
  | .currencies =>
    let [] ← currency t | none
    return .currency
  | .collations =>
    let [] ← collation t | none
    return .collation
  | _ => none

end Read

def parse (ts : Tokens) := Read.service ts <|> Read.zone ts
end JsProof.Test262.IntlCatalogDisplay
