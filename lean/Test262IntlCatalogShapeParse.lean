import Test262IntlCatalogShapeLex

/-!
After checking both calls at the same key, parse the entire
key-specific body. Neither the duplicate test nor a final membership
assertion may be omitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogShape
open Values Objects


open IntlNumeral.Read (Words template)
open IntlCatalogEntry.Read (interpolation introFor)
open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def beginFor (k : Group) := introFor k "let" ++ [.word k.array,.rp,.lc]

def test (k : Group) (currency : Bool) (ts : Tokens) : Option Tokens := do
  let name := if currency then "codeRE" else "typeRE"
  let expression := if currency then "#code" else "#type"
  let label := interpolation k ++ if currency then " is a 3-letter ISO 4217 currency code"
    else " matches the 'type' production"
  let t ← take ([.word "const",.word name,.eq,.word expression,.semi] ++ beginFor k) ts
  take [.word "assert",.lp,.word name,.dot,.word "test",.lp,.word k.name,.rp,.comma,
    template label,.rp,.semi,.rc] t

def member (k : Group) (neg : Bool) (x : String) : Words :=
  let cond : Words := if neg then [.bang] else []
  [.lp] ++ cond ++ [.word k.array,.dot,.word "includes",.lp,.str (ascii x),.rp]

def canonical (k : Group) (ts : Tokens) : Option Tokens := do
  let t ← take (beginFor k) (← test k false ts)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "Intl",.dot,
    .word "Locale",.lp,.str (ascii "und"),.comma,.lc,.word k.name,.rc,.rp,.dot,.word k.name,
    .comma,.word k.name,.comma,template (interpolation k ++ " is canonicalised"),.rp,.semi,.rc] t
  match k with
  | .calendars => assertion (member k false "gregory") t
  | .collations =>
    let t ← assertion (member k true "standard") t
    assertion (member k true "search") t
  | _ => some t

def zones (ts : Tokens) : Option Tokens := do
  let t ← take (beginFor .zones) ts
  take [.word "assert",.lp,.word "isCanonicalizedStructurallyValidTimeZoneName",.lp,
    .word "timeZone",.rp,.comma,
    template "${timeZone} is a canonicalised and structurally valid time zone name",.rp,.semi,.rc] t

def units (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "const",.word "simpleSanctioned",.eq,.word "allSimpleSanctionedUnits",
    .lp,.rp,.semi] ++ beginFor .units) ts
  let t ← take [.word "assert",.lp,.word "simpleSanctioned",.dot,.word "includes",.lp,
    .word "unit",.rp,.comma,template "${unit} is a simple, sanctioned unit",.rp,.semi] t
  take [.word "assert",.lp,.bang,.word "unit",.dot,.word "includes",.lp,.str (ascii "-per-"),
    .rp,.comma,template "${unit} isn't a compound unit",.rp,.semi,.rc] t

end Read

def parse (ts : Tokens) : Option Program := do
  let (k,t) ← IntlCatalogEntry.Read.start ts
  let t ← Read.arrays k t
  let [] ← (match k with
    | .zones => Read.zones t
    | .currencies => Read.test k true t
    | .units => Read.units t
    | _ => Read.canonical k t) | none
  return k

end JsProof.Test262.IntlCatalogShape
