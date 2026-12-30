import Test262IntlSupportedDefaultSyntax

/-!
Direct services with one property-check loop or two array comparisons.
The result-type case uses en because the write-probe proof depends
on the original value not being the helper's replacement string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedShape
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (service assertion ascii)
open Intl (Service)
open PromiseMethod (take message)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSupportedDefault.lexAll

inductive Program where
  | properties (service : Service)
  | comparisons (service : Service) (single : Text) (requested : List Text)
  deriving Repr, Lean.ToExpr

namespace Read
def method : List Lexeme := [.dot,.word "supportedLocalesOf"]

def compare : List Lexeme := [.word "assert",.dot,.word "compareArray",.lp]
def specific (ts : Tokens) : Option Program := do
  let (s,t) ← service (← take (assertion ++ [.word "typeof"]) ts)
  let t ← message (← take (method ++ [.comma,.str (ascii "function")]) t)
  let start := compare ++ [.word "Intl",.dot,.word s.name] ++ method ++ [.lp]
  let ⟨.str single,_⟩::t ← take start t | none
  let t ← take [.rp,.comma,.lb,.str single,.rb,.rp,.semi,.word "const",.word "multiLocale",.eq] t
  let (many,t) ← IntlCanonical.Read.array t
  let [] ← take ([.semi] ++ start ++ [.word "multiLocale",.comma,.lc,.word "localeMatcher",
      .colon,.str (ascii "lookup"),.rc,.rp,.comma,.word "multiLocale",.rp,.semi]) t | none
  return .comparisons s single many

def first (name op : String) : List Lexeme := assertion ++ [.word name,.dot,.word op,.lp,
  .word "result",.rp,.comma]

def inspect (t : Tokens) : Option Tokens := do
  let t ← message (← take (first "Array" "isArray" ++ [.word "true"]) t)
  let t ← message (← take (first "Object" "getPrototypeOf" ++ [.word "Array",.dot,
    .word "prototype"]) t)
  message (← take (first "Object" "isExtensible" ++ [.word "true"]) t)
end Read
end JsProof.Test262.IntlSupportedShape
