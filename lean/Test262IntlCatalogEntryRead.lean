import Test262IntlNumeralLex
import ObjectIntlCatalog

/-!
Match complete supportedValuesOf loops. Every loop is bound to
the key it read, constructor, option name, and the corresponding
resolvedOptions field. Names in diagnostic templates are also bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogEntry
open Values Objects


open Intl.Catalogue
open Intl.Options (ascii)
open PromiseMethod (Reader take)
open IntlNumeral.Read (template Words text)

abbrev KeyType := Intl.Catalogue.Kind
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

inductive Program where
  | observe (kind : KeyType) (service : Intl.Service) (twice : Bool)
  | mapping
  deriving Repr, Lean.ToExpr

namespace Read

def start : Reader KeyType := fun ts => do
  let ⟨.word name,_⟩::t ← take [.word "const"] ts | none
  let (x,t) ← text (← take [.eq,.word "Intl",.dot,.word "supportedValuesOf",.lp] t)
  let k ← parseKind x
  guard (name = k.array)
  return (k,← take [.rp,.semi] t)

def inspect (k : KeyType) : Words :=
  [.word "obj",.dot,.word "resolvedOptions",.lp,.rp,.dot,.word k.name]

def introFor (k : KeyType) (decl : String) : Words :=
  [.word "for",.lp,.word decl,.word k.name,.word "of"]

def receiver (k : KeyType) (decl : String) : Reader Intl.Service := fun ts => do
  let ⟨.word ctor,_⟩::t ← take [.rp,.lc,.word decl,.word "obj",.eq,.word "new",.word "Intl",.dot] ts
    | none
  let s ← Intl.Service.parse ctor
  let t ← take [.lp,.str (ascii "en"),.comma,.lc] t
  let t ← if k = .currencies ∨ k = .units then
      take [.word "style",.colon,.str (ascii k.name),.comma] t else some t
  return (s,← take [.word k.name,.rc,.rp,.semi] t)

def interpolation (k : KeyType) := "${" ++ k.name ++ "}"

def direct (k : KeyType) : Reader Intl.Service := fun ts => do
  let ⟨.word decl,_⟩::t ← take [.word "for",.lp] ts | none
  guard (decl = "let" ∨ decl = "const")
  let t ← take [.word k.name,.word "of",.word k.array] t
  let (s,t) ← receiver k decl t
  let t ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ inspect k) t
  let msg := interpolation k ++ " is supported by " ++ s.name
  return (s,← take [.comma,.word k.name,.comma,template msg,.rp,.semi,.rc] t)

def inclusion (k : KeyType) : Words :=
  [.word k.array,.dot,.word "includes",.lp,.word k.name,.rp]

def helper : KeyType → Option String
  | .calendars => some "allCalendars"
  | .numerals => some "allNumberingSystems"
  | .units => some "allSimpleSanctionedUnits"
  | _ => none

def again (k : KeyType) (s : Intl.Service) (ts : Tokens) : Option Tokens := do
  let name ← helper k
  let t ← take (introFor k "let" ++ [.word name,.lp,.rp]) ts
  let (owner,t) ← receiver k "let" t
  guard (owner = s)
  let t ← take ([.word "if",.lp] ++ inspect k ++ [.same,.word k.name,.rp,.lc]) t
  let yes := interpolation k ++ " supported but not returned by supportedValuesOf"
  let no := interpolation k ++ " not supported but returned by supportedValuesOf"
  let t ← take ([.word "assert",.lp] ++ inclusion k ++ [.comma,template yes,.rp,.semi,
    .rc,.word "else",.lc]) t
  take ([.word "assert",.lp,.bang] ++ inclusion k ++ [.comma,template no,.rp,.semi,.rc,.rc]) t

def mapped (ts : Tokens) : Option Tokens := do
  let t ← take (introFor .numerals "let" ++ [.word "Object",.dot,.word "keys",.lp,
    .word "numberingSystemDigits",.rp,.rp,.lc]) ts
  let message := interpolation .numerals ++ " with simple digit mappings is supported"
  take ([.word "assert",.lp] ++ inclusion .numerals ++ [.comma,template message,.rp,.semi,.rc]) t

end Read

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← Read.start ts
  if kind = .numerals then
    if let some [] := Read.mapped t then return .mapping
  let (service,t) ← Read.direct kind t
  if t.isEmpty then return .observe kind service false
  let [] ← Read.again kind service t | none
  return .observe kind service true
end JsProof.Test262.IntlCatalogEntry
