import Test262IntlDurationSplitHelpers

/-!
Both outer loops and the complete residual pass. Keep BigInt and
Number conversions on the exact source side of the subtraction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open IntlDurationTime (Period periods)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)

structure Program where
  units : List Period
  deriving Repr, Lean.ToExpr

namespace Read
def unitName : Reader Period
  | ⟨.str name,_⟩::t => do
    let k ← periods.find? (fun k => decide (ascii k.axis.name = name))
    return (k,t)
  | _ => none
def zeroes : List Lexeme := periods.flatMap (fun k =>
  [.word k.axis.name,.colon,.number 0,.comma])

def constants (ts : Tokens) : Option (List Period × Tokens) := do
  let t ← take IntlDurationPower.Read.init ts
  let (ks,t) ← IntlDurationPower.Read.array unitName 7 (← take (IntlDurationPower.Read.vector "units") t)
  let t ← take [.semi,.word "const",.word "zeroDuration",.eq,.lc] t
  let t ← take (zeroes ++ [.rc,.semi]) t
  let t ← take [.word "const",.word "maxTimeDuration",.eq,.word "BigInt",.lp,.word "Number",
    .dot,.word "MAX_SAFE_INTEGER",.rp,.star,perSecond,.plus,.word "#999_999_999n",.semi] t
  return (ks,t)

def loop (name : String) (start : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "let",.word name,.eq] ts
  let t ← take start t
  take [.semi,.word name,.word "#<",.word "units",.dot,.word "length",.semi,.increment,.word name,.rp,.lc] t

def select (unit index : String) : List Lexeme :=
  [.word "let",.word unit,.eq,.word "units",.lb,.word index,.rb,.semi]

def convert (divide : Bool) (unit value : String) : List Lexeme :=
  [.word (mapper divide),.lp,.word unit,.comma,.word value,.rp,.semi]

def begin (ts : Tokens) : Option Tokens := do
  let t ← take (select "unit" "i") (← loop "i" [.number 0] ts)
  let t ← loop "j" [.word "i",.plus,.number 1] t
  let t ← take [.word "let",.word "maxUnit",.eq] t
  let t ← take (convert true "unit" "maxTimeDuration") t
  let t ← take [.word "let",.word "adjusted",.eq,.word "BigInt",.lp,
    .word "Number",.lp,.word "maxUnit",.rp,.rp,.semi] t
  let t ← take [.word "if",.lp,.word "adjusted",.word "#<=",.word "maxUnit",.rp,.lc,
    .word "maxUnit",.eq,.word "adjusted",.semi,.rc,.word "else",.lc] t
  let t ← take [.word "maxUnit",.eq,.word "BigInt",.lp,.word "nextDown",.lp,
    .word "Number",.lp,.word "maxUnit",.rp,.rp,.rp,.semi,.rc] t
  let t ← take [.word "let",.word "remaining",.eq,.word "maxTimeDuration",.minus] t
  let t ← take (convert false "unit" "maxUnit") t
  take [.word "let",.word "maxDuration",.eq,.lc,.word "#...",.word "zeroDuration",.comma,
    .lb,.word "unit",.rb,.colon,.word "Number",.lp,.word "maxUnit",.rp,.comma,.rc,.semi] t

def smaller (ts : Tokens) : Option Tokens := do
  let t ← take (select "smallerUnit" "k") (← loop "k" [.word "j"] ts)
  let t ← take [.word "let",.word "remainingSmallerUnit",.eq] t
  let t ← take (convert true "smallerUnit" "remaining") t
  let t ← take [.word "maxDuration",.lb,.word "smallerUnit",.rb,.eq,.word "Number",
    .lp,.word "remainingSmallerUnit",.rp,.semi,.word "remaining",.word "#-="] t
  let t ← take (convert false "smallerUnit" "remainingSmallerUnit") t
  take [.rc,.word "assert",.dot,.word "sameValue",.lp,.word "remaining",.comma,
    .word "#0n",.comma,.str (ascii "zero remaining nanoseconds"),.rp,.semi] t

end Read
end JsProof.Test262.IntlDurationSplit
