import Test262IntlDurationSplitIterations

/-!
The assertion order differs across outcomes. An expression is formatted
before checking the diagnostic for successful calls. A failing call is
delayed by an arrow function until after the diagnostic has been built.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
open Intl.Options (ascii)

namespace Read
def invoke (name : String) : List Lexeme :=
  [.word "df",.dot,.word "format",.lp,.word name,.rp,.comma]

def assertion (good : Bool) (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot] ts
  let message : List Lexeme := [.word ("#" ++ name),.rp,.semi]
  if good then
    let t ← take [.word "sameValue",.lp,.word "typeof"] t
    let t ← take (invoke name) t
    take ([.str (ascii "string"),.comma] ++ message) t
  else
    let t ← take [.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
    let ⟨.arrow,false⟩::t := t | none
    take message (← take (invoke name) t)

def copy (good : Bool) (pos neg : String) (ts : Tokens) : Option Tokens := do
  let t ← assertion good pos ts
  let t ← take [.word "let",.word neg,.eq,.word "negatedDuration",.lp,.word pos,.rp,.semi] t
  assertion good neg t

def increase (ts : Tokens) : Option Tokens :=
  take [.word "let",.word "tooLargeDuration",.eq,.lc,.word "#...",.word "maxDuration",.comma,
    .word "nanoseconds",.colon,.word "maxDuration",.dot,.word "nanoseconds",.plus,
    .number 1,.comma,.rc,.semi] ts
end Read

def parse (ts : Tokens) : Option Program := do
  let (ks,t) ← Read.constants (← Read.helpers ts)
  let t ← Read.smaller (← Read.begin t)
  let t ← Read.copy true "maxDuration" "minDuration" t
  let t ← Read.copy false "tooLargeDuration" "tooSmallDuration" (← Read.increase t)
  let [] ← take [.rc,.rc] t | none
  return ⟨ks⟩

def verify (p : Program) := decide (p.units = IntlDurationTime.periods)
end JsProof.Test262.IntlDurationSplit
