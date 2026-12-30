import Test262IntlDigitReadsSyntax

/-!
A semicolon may be omitted between two statements only if the next
assert starts on a new line. The three uses of res, namespace receiver
and literal key names are checked in full.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitReads
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open IntlConstruction.Read (ascii assertion)
open IntlDigitOptions.Read (numeric)
open IntlReject.Read (throws)
open Intl.Digits.Getters (Mode)

namespace Read
def boundary : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "assert",true⟩::t => some (⟨.word "assert",true⟩::t)
  | _ => none

def tail : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::⟨.rp,_⟩::t => boundary t
  | ⟨.rp,_⟩::t => boundary t
  | _ => none

def service : List Lexeme := [.word "Intl",.dot,.word "NumberFormat"]
def beginArg := service ++ [.lp,.word "undefined",.comma,.lc,.word Mode.significant.high,.colon]
def digit (key : String) : Reader Nat := fun ts => do
  let ⟨.number n,_⟩::t ← take (assertion ++ [.word "res",.dot,.word "resolvedOptions",
    .lp,.rp,.dot,.word key,.comma]) ts | none
  return (n,← tail t)

def method (ts : Tokens) : Option Program := do
  let (bad,t) ← numeric (← take beginArg (← throws "RangeError" ts))
  let (good,t) ← numeric (← take ([.rc,.rp,.semi,.rc,.rp,.semi,.word "var",.word "res",
    .eq] ++ beginArg) t)
  let t ← boundary (← take [.rc,.rp] t)
  let t ← tail (← take (assertion ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,
    .word "res",.rp,.comma] ++ service ++ [.dot,.word "prototype"]) t)
  let (lo,t) ← digit Mode.significant.low t
  let (hi,[]) ← digit Mode.significant.high t | none
  return .method bad good lo hi
end Read

def parse : Tokens → Option Program
  | ⟨.word "var",line⟩::⟨.word "calls",line'⟩::ts =>
    Read.fractions (⟨.word "var",line⟩::⟨.word "calls",line'⟩::ts)
  | ⟨.word "var",line⟩::ts => Read.flags (⟨.word "var",line⟩::ts)
  | ts => Read.method ts
end JsProof.Test262.IntlDigitReads
