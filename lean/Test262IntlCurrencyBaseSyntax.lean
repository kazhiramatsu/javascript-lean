import Test262IntlNumberUnitRead
import ObjectIntlCurrencyBaseConversion

/-!
Closed NumberFormat option records. Preserve no-line-terminator restrictions on return statements. Every call and locale argument is checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCurrencyBase
open Values Objects


open PromiseMethod (take sameLine Reader)
open IntlNumeral.Read (text rows template Words)
open IntlNumberUnit.Read (q make)
open Intl.CurrencyBase (Cell)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll
inductive Program where
  | missing
  | values (valid invalid : List Cell)
  deriving Lean.ToExpr, Repr

namespace Read
def source : Words :=
  [.word "var",.word "defaultLocale",.eq,.word "getLocaleBaseName",.lp] ++
    make ++ [.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale",.rp,.semi]

def value (ts : Tokens) : Option (Cell × Tokens) := do
  if let some (s,t) := text ts then return (.direct s,t)
  let t ← take [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,.word "return"] ts
  let (v,t) ← if let some (s,u) := text t then do
    guard (sameLine t)
    pure (some s,u)
  else pure (none,t)
  return (.object v,← take [.semi,.rc,.rc] t)

def array (name : String) (ts : Tokens) : Option (List Cell × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.lb] ts
  let (xs,t) ← rows value 120 t
  guard (!xs.isEmpty)
  return (xs,← take [.semi] t)

def build (extended style supplied : Bool) : Words :=
  let keyword : Words := if extended then [.plus,q "-u-cu-krw"] else []
  let kind : Words := if style then [.word "style",.colon,q "currency"] else []
  let comma : Words := if supplied && style then [.comma] else []
  let cash : Words := if supplied then [.word "currency",.colon,.word "value"] else []
  make ++ [.lb,.word "defaultLocale"] ++ keyword ++ [.rb,.comma,.lc] ++
    kind ++ comma ++ cash ++ [.rc,.rp,.semi]

def raised (extended style supplied : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,
    .word (if supplied then "RangeError" else "TypeError"),.comma,.word "function",.lp,.rp,.lc,
    .word "return"] ts
  guard (sameLine t)
  let t ← take (build extended style supplied) t
  let msg : Words :=
    if supplied then [q "Invalid currency value ",.plus,.word "value",.plus,q " was not rejected."]
    else if extended then
      [q "Throws TypeError when currency code is not specified; Currenty code from Unicode locale extension sequence is ignored."]
    else [q "Throws TypeError when currency code is not specified."]
  take ([.rc,.comma] ++ msg ++ [.rp,.semi]) t

def missing (ts : Tokens) : Option Program := do
  let t ← take source ts
  let t ← raised false true false t
  let [] ← raised true true false t | none
  return .missing
end Read
end JsProof.Test262.IntlCurrencyBase
