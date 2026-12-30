import Test262IntlDigitOptionsSyntax
import ObjectIntlDigitsGetterEffects

/-!
Parse both accessor forms. The first performs implicit undefined
returns, while the second uses two declared functions with flags.
Reject ASI between a return and its supplied numeric value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitReads
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message Reader)
open IntlConstruction.Read (ascii assertion)
open Intl.Digits.Getters (Mode)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDigitOptions.lexAll

inductive Program where
  | fractions
  | flags
  | method (bad good : Number) (low high : Nat)
  deriving Lean.ToExpr, Repr

namespace Read
def lit (s : String) : Lexeme := .str (ascii s)
def getter (k : String) : List Lexeme :=
  [.word "get",.word k,.lp,.rp,.lc,.word "calls",.dot,.word "push",.lp,lit k,.rp,.rc]
def recorded (n : Nat) (k : String) : List Lexeme :=
  assertion ++ [.word "calls",.lb,.number n,.rb,.comma,lit k,.rp,.semi]

def fractions (ts : Tokens) : Option Program := do
  let t ← take ([.word "var",.word "calls",.eq,.lb,.rb,.semi] ++ IntlDigitOptions.Read.call ++
    [lit "en",.comma,.lc] ++ getter Mode.fraction.low ++ [.comma] ++ getter Mode.fraction.high ++
    [.rc,.rp,.semi]) ts
  let [] ← take (assertion ++ [.word "calls",.dot,.word "length",.comma,.number 2,.rp,.semi] ++
    recorded 0 Mode.fraction.low ++ recorded 1 Mode.fraction.high) t | none
  return .fractions

def minimum := "minimumSignificantDigitsRead"
def maximum := "maximumSignificantDigitsRead"
def declare (name : String) : List Lexeme :=
  [.word "var",.word name,.eq,.word "false",.semi]
def body (name : String) : List Lexeme := [.word "function",.word name,.lp,.rp,.lc]
def check (x : String) (ts : Tokens) : Option Tokens :=
  do message (← take (assertion ++ [.word x,.comma,.word "false"]) ts)
def set (x : String) (ts : Tokens) : Option Tokens := do
  let ⟨.number 1,false⟩::t ← take [.word x,.eq,.word "true",.semi,.word "return"] ts | none
  take [.semi,.rc] t

def descriptor (k fn : String) : List Lexeme :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word "options",.comma,lit k,.comma,
   .lc,.word "get",.colon,.word fn,.rc,.rp,.semi]

def flags (ts : Tokens) : Option Program := do
  let a := "readMinimumSignificantDigits"
  let b := "readMaximumSignificantDigits"
  let t ← take (declare minimum ++ declare maximum ++ body a) ts
  let t ← set minimum (← check maximum (← check minimum t))
  let t ← set maximum (← check maximum (← take (body b) t))
  let t ← take ([.word "var",.word "options",.eq,.lc,.rc,.semi] ++ descriptor Mode.significant.low a
    ++ descriptor Mode.significant.high b ++ IntlDigitOptions.Read.call ++
    [lit "de",.comma,.word "options",.rp,.semi]) t
  let t ← message (← take [.word "assert",.lp,.word minimum] t)
  let [] ← message (← take [.word "assert",.lp,.word maximum] t) | none
  return .flags
end Read
end JsProof.Test262.IntlDigitReads
