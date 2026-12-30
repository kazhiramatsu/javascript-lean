import Test262IntlDigitOptionsValues
import Test262IntlInvalidOptionsRead

/-!
Use the checked decimal reader, including fractional increments.
Exactly one literal is evaluated in each endpoint call. A line
terminator after return invalidates the callback projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message Reader)
open IntlConstruction.Read (ascii assertion)
open IntlReject.Read (throws)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlInvalidOptions.lexAll

namespace Read
def numeric (ts : Tokens) : Option (Number × Tokens) := do
  let (.primitive (.number n),t) ← IntlInvalidOptions.Read.value ts | none
  return (n,t)

def call : List Lexeme := [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp]
def start := call ++ [.word "undefined",.comma,.lc]

def endpoint (ts : Tokens) : Option Trial := do
  let ⟨.word name,_⟩::⟨.colon,_⟩::t ← take ([.word "let",.word "wontThrow",.eq] ++ start) ts | none
  let side ← if name = "maximumFractionDigits" then some End.maximum
    else if name = "minimumFractionDigits" then some End.minimum else none
  let (good,t) ← numeric t
  let t ← throws "RangeError" (← take [.rc,.rp,.semi] t)
  let ⟨.word "return",_⟩::⟨.word "new",false⟩::t := t | none
  let (bad,t) ← numeric (← take (start.drop 1 ++ [.word name,.colon]) t)
  let [] ← message (← take [.rc,.rp,.semi,.rc] t) | none
  return .limits side good bad

def currency (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take (assertion ++ [.lp] ++ call ++ [.str (ascii "en"),.comma,.lc,.word "style",
    .colon,.str (ascii "currency"),.comma,.word "currency",.colon]) ts
  let ⟨.str code,_⟩::t := t | none
  let (x,t) ← numeric (← take [.comma,.word "maximumFractionDigits",.colon] t)
  let ⟨.number k,_⟩::t ← take [.rc,.rp,.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,
    .word "maximumFractionDigits",.comma] t | none
  return (.amount code x k,← message t)
end Read
end JsProof.Test262.IntlDigitOptions
