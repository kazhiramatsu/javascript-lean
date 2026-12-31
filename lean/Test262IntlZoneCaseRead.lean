import Test262IntlZoneCaseRows
import Test262IntlTemporalStyleTokens

/-!
Read both sides of the array, including both spreads, the Set
construction, both String calls and all formatter arguments and
diagnostic templates. Templates contain a single bare identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlZoneCase
open Values (Text Number)
open Objects


open Intl.ZoneCase
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)

open IntlDateFraction (take)
open IntlTemporalStyle (msg)
abbrev Tokens := Runtime.Tokens

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '.','.'::'.'::rest => some (.symbol (.word "..."),rest)
  | '.','.'::_ => none
  | c,t => IntlTemporalStyle.next line c t

def lexAll := IntlLocaleCut.lexAll next

def front (ts : Tokens) : Option Tokens :=
  take [.word "const",.word "timeZoneIdentifiers",.eq,.lb] ts

def diagnostic (v : String) :=
  msg ("Time zone created from string \"${" ++ v ++ "}\"")

def assertion (v : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.str (ascii "en"),.comma,.lc,.word "timeZone",.colon,.word v,.rc,.rp,.dot,
    .word "resolvedOptions",.lp,.rp,.dot,.word "timeZone",.comma,.word "id",.comma,diagnostic v,.rp,
    .semi]

def back (ts : Tokens) : Option Tokens := do
  let t ← take [.rb,.semi,.word "const",.word "ids",.eq,.lb,.word "...",.word "new",.word "Set",.lp,.lb,
    .word "...",.word "timeZoneIdentifiers",.comma,.word "...",.word "Intl",.dot,
    .word "supportedValuesOf",.lp,.str (ascii "timeZone"),.rp,.rb,.rp,.rb,.semi] ts
  let t ← take [.word "for",.lp,.word "const",.word "id",.word "of",.word "ids",.rp,.lc,.word "const",
    .word "lower",.eq,.word "id",.dot,.word "toLowerCase",.lp,.rp,.semi,.word "const",
    .word "upper",.eq,.word "id",.dot,.word "toUpperCase",.lp,.rp,.semi] t
  let t ← assertion "id" t
  let t ← assertion "upper" t
  let t ← assertion "lower" t
  take [.rc] t

def accepts (f : Tokens → Option Tokens) (s : String) :=
  match lexAll s with
  | .ok ts => match f ts with
    | some [] => true
    | _ => false
  | _ => false

structure Source where
  opening : String
  rows : Block
  last : String
  ending : String

def Source.body (p : Source) :=
  p.opening ++ "\n" ++ p.rows.body ++ "  \"" ++ p.last ++ "\"\n" ++ p.ending

def Source.labels (p : Source) := p.rows.labels ++ [ascii p.last]

def starts : List Text → List Text → Bool
  | [],_ => true
  | x::xs,y::ys => decide (x=y) && starts xs ys
  | _,_ => false

def checkFields (opening last ending : String) (labels : List Text) :=
  accepts front opening && nameOK last && accepts back ending &&
    decide (labels.length = 595) && starts leading labels

def verify (p : Source) := checkFields p.opening p.last p.ending p.labels

end JsProof.Test262.IntlZoneCase
