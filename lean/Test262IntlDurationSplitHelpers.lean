import Test262IntlDurationTimeHelper

/-!
Require the actual typed-view helper, the shallow spread, every
per-unit BigInt multiplier and divisor, and the explicit normalization
of signed zero. Disallow line terminators after return and throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open IntlDurationTime (Period periods)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDurationTime.lexAll

namespace Read
def sameLine (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨_,false⟩::_ => some ts
  | _ => none

def negated (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "negatedDuration",.lp,.word "duration",.rp,.lc] ts
  let t ← take [.word "let",.word "result",.eq,.lc,.word "#...",.word "duration",.rc,.semi] t
  let t ← take [.word "for",.lp,.word "let",.word "key",.word "of",.word "Object",.dot,
    .word "keys",.lp,.word "result",.rp,.rp,.lc] t
  let t ← take [.word "result",.lb,.word "key",.rb,.eq,.minus,.word "result",.lb,
    .word "key",.rb,.plus,.number 0,.semi,.rc,.word "return"] t
  IntlDurationTime.Read.returns [.word "result"] t

def perSecond := Lexeme.word "#1_000_000_000n"
def factors : Period → List Lexeme
  | .days => [.word "#86400n",.star,perSecond]
  | .hours => [.word "#3600n",.star,perSecond]
  | .minutes => [.word "#60n",.star,perSecond]
  | .seconds => [perSecond]
  | .milliseconds => [.word "#1_000_000n"]
  | .microseconds => [.word "#1_000n"]
  | .nanoseconds => []

def byUnit (divide : Bool) (k : Period) : List Lexeme :=
  match factors k with
  | [] => []
  | [d] => [if divide then .word "#/" else .star,d]
  | ds => if divide then [.word "#/",.lp] ++ ds ++ [.rp] else .star :: ds

def arm (divide : Bool) (t : Tokens) (k : Period) : Option Tokens := do
  let t ← take [.word "case",.str (ascii k.axis.name),.colon,.word "return"] t
  take (.word "value"::(byUnit divide k ++ [.semi])) (← sameLine t)

def mapper (divide : Bool) : String :=
  if divide then "fromNanoseconds" else "toNanoseconds"

def switches (divide : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word (mapper divide),.lp,.word "unit",.comma,.word "value",.rp,.lc] ts
  let t ← take [.word "switch",.lp,.word "unit",.rp,.lc] t
  let t ← periods.foldlM (arm divide) t
  let t ← take [.rc,.word "throw"] t
  take [.word "new",.word "Error",.lp,.str (ascii "invalid unit:"),.plus,.word "unit",.rp,.semi,.rc]
    (← sameLine t)

def helpers (ts : Tokens) : Option Tokens := do
  let t ← IntlDurationTime.Read.previous "var" ts
  switches false (← switches true (← negated t))

end Read
end JsProof.Test262.IntlDurationSplit
