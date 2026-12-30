import Test262IntlCanonicalSyntax

/-!
Full Script readers keep the names, prototypes, receivers, indices
and helper calls explicit. The throwing function expression requires
its operand on the same line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (assertion ascii)
open PromiseMethod (take message)
open IntlCanonical.Read (array callee)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Profile where
  | plain | array | property
  deriving Repr, Lean.ToExpr

inductive Program where
  | fresh (other raw expected : Text)
  | poison (raw expected : Text)
  | descriptor (a b x y : Text)
  deriving Repr, Lean.ToExpr

namespace Read
def declare : List Lexeme := [.word "var",.word "locales",.eq]
def result : List Lexeme := [.word "result",.eq] ++ callee ++ [.lp]
def request : List Lexeme := [.word "var"] ++ result
def member (k : String) : List Lexeme := [.word "result",.dot,.word k]
def compare (ts : Tokens) (lhs rhs : List Lexeme) : Option Tokens := do
  message (← take (assertion ++ lhs ++ [.comma] ++ rhs) ts)

def identity (other : Text) (ts : Tokens) : Option Program := do
  let ([raw],t) ← array (← take request ts) | none
  let t ← compare (← take [.rp,.semi] t)
    [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "result",.rp]
    [.word "Array",.dot,.word "prototype"]
  let t ← compare t (member "constructor") [.word "Array"]
  let t ← message (← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "result",.comma,.word "locales"] t)
  let t ← compare t (member "length") [.number 1]
  let t ← message (← take ([.word "assert",.lp] ++ member "hasOwnProperty" ++
    [.lp,.str (ascii "0"),.rp]) t)
  let ⟨.str expected,_⟩::t ← take (assertion ++ [.word "result",.lb,.number 0,.rb,.comma]) t | none
  let [] ← message t | none
  return .fresh other raw expected

def poison (ts : Tokens) : Option Program := do
  let t ← take [.word "Array",.dot,.word "prototype",.dot,.word "push",.eq,
    .word "function",.lp,.rp,.lc,.word "throw"] ts
  let ⟨.number 42,false⟩::t := t | none
  let ([raw],t) ← array (← take ([.semi,.rc,.semi,.word "var",.word "arr",.eq] ++
    callee ++ [.lp]) t) | none
  let ([expected],t) ← array (← take ([.rp,.semi] ++ IntlCanonical.Read.compare ++
    [.word "arr",.comma]) t) | none
  let [] ← message t | none
  return .poison raw expected
end Read
end JsProof.Test262.IntlCanonicalReturn
