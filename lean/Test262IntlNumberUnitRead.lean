import Test262IntlNumeralLex
import ObjectIntlOptions

/-!
Read the exact currency loop, unit loop or conflicting options. The no-line-terminator condition immediately before => is significant. The template grammar only admits the specified interpolation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberUnit
open Values Objects


open Intl.Options (ascii)
open IntlNumeral.Read (text rows template Words)
open PromiseMethod (Reader sameLine take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

inductive Program where
  | order (unit currency : Text)
  | codes (accepted : Bool) (xs : List Text)
  | units (xs : List Text)
  deriving Repr, Lean.ToExpr

namespace Read
def q (s : String) := Runtime.Lexeme.str (ascii s)
def make : Words := [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp]
def fail (error : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word error,.comma,.lp,.rp] ts
  guard (sameLine t)
  take [.arrow] t

def conflict (money : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← fail (if money then "TypeError" else "RangeError") ts
  let t ← take ([.lc] ++ make ++ [.lb,.rb,.comma,.lc,.word "style",.colon,
    q (if money then "currency" else "unit"),.comma,.word (if money then "unit" else "currency"),
    .colon]) t
  let (value,tail) ← text t
  return (value,← take [.rc,.rp,.rc,.rp,.semi] tail)

def order (ts : Tokens) : Option Program := do
  let (u,t) ← conflict true ts
  let (c,[]) ← conflict false t | none
  return .order u c

def normal : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "format",.dot,.word "resolvedOptions",.lp,.rp,
    .dot,.word "currency",.comma,.word "code",.dot,.word "toUpperCase",.lp,.rp,.comma,
    q "Currency ",.plus,.word "code",.plus,q " was not correctly accepted.",.rp,.semi]

def expected : Words :=
  [.rc,.comma,q "Invalid currency code '",.plus,.word "code",.plus,q "' was not rejected.",.rp,.semi]

def codes (valid : Bool) (ts : Tokens) : Option Program := do
  let name := if valid then "wellFormedCurrencyCodes" else "invalidCurrencyCodes"
  let t ← take [.word "var",.word name,.eq,.lb] ts
  let (xs,t) ← rows text 120 t
  guard (!xs.isEmpty)
  let t ← take [.semi,.word name,.dot,.word "forEach",.lp,.word "function",.lp,.word "code",.rp,.lc] t
  let t ← if valid then some t else take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.word "function",.lp,.rp,.lc] t
  let t ← take ([.word "var",.word "format",.eq] ++ make ++ [.lb,q "de-de",.rb,.comma,.lc,
    .word "style",.colon,q "currency",.comma,.word "currency",.colon,.word "code",.rc,.rp,.semi]) t
  let t ← take (if valid then normal else expected) t
  let [] ← take [.rc,.rp,.semi] t | none
  return .codes valid xs

def units (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "units",.eq,.lb] ts
  let (xs,t) ← rows text 120 t
  guard (!xs.isEmpty)
  let t ← take [.semi,.word "for",.lp,.word "const",.word "unit",.word "of",.word "units",.rp,.lc] t
  let t ← fail "RangeError" t
  let [] ← take (make ++ [.word "undefined",.comma,.lc,.word "style",.colon,q "unit",.comma,
    .word "unit",.rc,.rp,.comma,template "Throw for ${unit}",.rp,.semi,.rc]) t | none
  return .units xs
end Read

def parse (ts : Tokens) :=
  Read.order ts <|> Read.codes true ts <|> Read.codes false ts <|> Read.units ts
end JsProof.Test262.IntlNumberUnit
