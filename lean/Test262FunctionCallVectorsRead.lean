import Test262FunctionCallVectorsTokens

/-! Decompose the three assertions and the counted loop. Messages may vary, but their optional operands are checked even on a successful assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def startFunction (name : String) (strict : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word name,.lp,.rp,.lc] ts
  if strict then take [.str (ascii "use strict"),.semi] t else return t

def sameStart := take [.word "assert",.dot,.word "sameValue",.lp]

def message (suffix : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨.str s,_⟩::t ← take [.comma] ts | none
  guard (s.length ≤ 512)
  take (suffix ++ [.rp,.semi]) t

def identity (id : String) (ts : Tokens) : Option Tokens := do
  message [] (← take [.word "this",.comma,.word id] (← sameStart ts))

def boxed (id ctorVar : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "this",.word "instanceof",.word ctorVar,.comma,.word "true"] (← sameStart ts)
  let t ← message [.plus,.word ctorVar] t
  message [] (← take [.word "this",.dot,.word "valueOf",.lp,.rp,.comma,.word id] (← sameStart t))

def count (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "arguments",.dot,.word "length",.comma] (← sameStart ts) | none
  guard (n ≤ 128)
  return (n,← message [] t)

def compareBody (strict : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if strict then identity "seenThis" ts else boxed "seenThis" "seenThisBox" ts
  let t ← take [.word "arguments",.dot,.word "length",.comma,.word "args",.dot,.word "length"]
    (← sameStart t)
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<",
    .word "args",.dot,.word "length",.semi,.word "i"] (← message [] t)
  let t ← sameStart (← take [.increment,.rp] (← tight t))
  let t ← take [.word "arguments",.lb,.word "i",.rb,.comma,.word "args",.lb,.word "i",.rb] t
  take [.rc] (← message [.plus,.word "i"] t)

def badCall (ts : Tokens) : Option (List V × Tokens) := do
  let (vs,t) ← loop "nonfuns" ts
  let t ← take [.word "Function",.dot,.word "prototype",.dot,.word "call",.dot,.word "apply",
    .lp,.word "nonfuns",.lb,.word "i",.rb] t
  return (vs,← catchLoop t)

end JsProof.Test262.FunctionCallVectors
