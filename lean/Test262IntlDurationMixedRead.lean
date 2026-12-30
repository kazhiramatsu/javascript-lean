import Test262IntlDurationTimeLex

/-!
Closed mixed-unit expression grammar. Distinguish Number and BigInt
division and modulo. Require every selected column, complete denominator,
operator order, conversion and assertion including the diagnostic labels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationMixed
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDurationTime.lexAll

structure Program where
  ms : Nat
  us : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def fixture : Program := ⟨4503599627370497000,4503599627370495000000⟩

namespace Read
def number : Reader Nat
  | ⟨.number n,_⟩::t => some (n,t)
  | ⟨.word "#4503599627370497_000",_⟩::t => some (4503599627370497000,t)
  | ⟨.word "#4503599627370495_000000",_⟩::t => some (4503599627370495000000,t)
  | _ => none

def clause (name : String) : List Lexeme := [Lexeme.word "let",.word name,.eq]
def trunc : List Lexeme := [.word "Math",.dot,.word "trunc",.lp]
def prop (key : String) : List Lexeme := [.word "duration",.dot,.word key]
def arg (micro : Bool) : List Lexeme := prop (if micro then "microseconds" else "milliseconds")
def scale (micro : Bool) := Lexeme.word (if micro then "#1e6" else "#1e3")
def conversion (micro : Bool) : List Lexeme :=
  [.word "Number",.lp,.word "BigInt",.lp] ++ arg micro ++ [.rp,.word "#/",
    .word (if micro then "#1_000_000n" else "#1_000n"),.rp]
def remainder (micro : Bool) : List Lexeme := [.lp] ++ arg micro ++ [.word "#%",scale micro,.rp]
def check : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def safe : List Lexeme := check ++ [.word "Number",.dot,.word "isSafeInteger",.lp]

def naive (ts : Tokens) : Option Tokens := do
  let t ← take (clause "durationSecondsNaive" ++ trunc ++ arg false) ts
  let t ← take ([.word "#/",scale false,.plus] ++ arg true ++ [.word "#/",scale true,.rp,.semi]) t
  let t ← take (safe ++ [.word "durationSecondsNaive",.rp,.comma,.word "false",.comma]) t
  take [.str (ascii "Naive approach incorrectly computes duration seconds as out-of-range"),.rp,.semi] t

def adjusted (ts : Tokens) : Option Tokens := do
  let t ← take (clause "durationSecondsExact" ++ conversion false ++ [.plus]) ts
  let t ← take (conversion true ++ [.plus] ++ trunc ++ [.lp]) t
  let t ← take (remainder false ++ [.star,scale false,.plus] ++ remainder true) t
  let t ← take [.rp,.word "#/",scale true,.rp,.semi] t
  let t ← take (safe ++ [.word "Number",.lp,.word "durationSecondsExact",.rp,.rp,.comma,
    .word "true",.comma]) t
  take [.str (ascii "Exact approach correctly computes duration seconds as in-range"),.rp,.semi] t

def format : List Lexeme := check ++ [.word "typeof",.word "df",.dot,.word "format",.lp,
  .word "duration",.rp,.comma,.str (ascii "string"),.comma,.word "#duration",.rp,.semi]
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take IntlDurationPower.Read.init ts
  let (m,t) ← Read.number (← take [.word "const",.word "duration",.eq,.lc,.word "milliseconds",.colon] t)
  let (u,t) ← Read.number (← take [.comma,.word "microseconds",.colon] t)
  let t ← take [.comma,.rc,.semi] t
  let [] ← take Read.format (← Read.adjusted (← Read.naive t)) | none
  return ⟨m,u⟩

def verify (p : Program) := decide (p = fixture)
end JsProof.Test262.IntlDurationMixed
