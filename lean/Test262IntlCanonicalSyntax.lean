import ObjectIntlCanonicalResult
import Test262IntlConstructionSyntax

/-!
Admit literal, omitted and passive array-like requests, plus a direct
alias of the intrinsic with the original two-argument assertion helper.
The locale-order case checks actual indices and the separate length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonical
open Values Objects


open PromiseMethod (take message)
open IntlConstruction.Read (assertion ascii)
open JsProof.Test262.Runtime (Lexeme)
open Intl.Canonical (Tags)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Source where
  | omitted | bare (field : Bool) | tag (s : Text) | array (xs : Tags)
  deriving Repr, Lean.ToExpr

structure Trial where
  input : Source
  expected : Tags
  deriving Repr, Lean.ToExpr

inductive Program where
  | order (source : Tags) (a b : Text)
  | direct (rows : List Trial)
  | loop (xs : Tags)
  deriving Repr, Lean.ToExpr

namespace Read
def callee : List Lexeme := [.word "Intl",.dot,.word "getCanonicalLocales"]
def compare : List Lexeme := [.word "assert",.dot,.word "compareArray",.lp]

def body : Nat → Tokens → Option (Tags × Tokens)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,⟨.str x,_⟩::t => do
    if let ⟨.rb,_⟩::rest := t then return ([x],rest)
    let (xs,t) ← body n (← take [.comma] t)
    return (x::xs,t)
  | _,_ => none

def array (ts : Tokens) : Option (Tags × Tokens) := do
  body 32 (← take [.lb] ts)

def argument : Tokens → Option (Source × Tokens)
  | ⟨.rp,_⟩::t => some (.omitted,t)
  | ⟨.str s,_⟩::⟨.rp,_⟩::t => some (.tag s,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::⟨.rp,_⟩::t => some (.bare false,t)
  | ⟨.lc,_⟩::t => do
    return (.bare true,← take [.str (ascii "a"),.colon,.number 0,.rc,.rp] t)
  | t => do
    let (xs,t) ← array t
    return (.array xs,← take [.rp] t)

def helper : List Lexeme := [.word "var",.word "gCL",.eq] ++ callee ++
  [.semi,.word "function",.word "assertArray",.lp,.word "l",.comma,.word "r",.rp,.lc] ++
  compare ++ [.word "l",.comma,.word "r",.comma,.word "r",.rp,.semi,.rc]

def trial : List Lexeme := [.word "assertArray",.lp,.word "gCL",.lp]
def rows : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← argument (← take trial t)
    let (xs,t) ← array (← take [.comma] t)
    return ⟨v,xs⟩::(← rows n (← take [.rp,.semi] t))

def main (ts : Tokens) : Option Program := do
  return .direct (← rows 16 (← take helper ts))
end Read
end JsProof.Test262.IntlCanonical
