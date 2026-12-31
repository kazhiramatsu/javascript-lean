import Test262FunctionNameForTemplate

/-! The outer array contains distinct ordinary pair identities. The flag is data supplied by the source and selects an expectation only. The initializer is parsed independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

structure Sample where
  code : Text
  named : Bool
  deriving Repr, Lean.ToExpr

def row (t : Tokens) : Option (Sample × Tokens) := do
  let (s,t) ← string (← take [.lb] t)
  let some _ := compile s | none
  let ⟨.word k,_⟩::t ← take [.comma] t | none
  guard (k == "true" || k == "false")
  return (⟨s,k == "true"⟩,← take [.rb,.comma] t)

def rows : Nat → Tokens → Option (List Sample × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb,.semi] t then return ([],t)
    let (r,t) ← row t
    let (rs,t) ← rows n t
    return (r::rs,t)

def table (t : Tokens) : Option (List Sample × Tokens) := do
  let (rs,t) ← rows 33 (← take [.word "var",.word "exprs",.eq,.lb] t)
  guard (!rs.isEmpty)
  return (rs,t)

def routine (name : String) := take [.word "function",.word name,.lp,.word "expr",.comma,.word "named",.rp,.lc]

def outside (name : String) := take [.rc,.word "for",.lp,.word "var",.lb,.word "expr",
  .comma,.word "named",.rb,.word "of",.word "exprs",.rp,.lc,.word name,.lp,
  .word "expr",.comma,.word "named",.rp,.semi,.rc]

def branch (ts : Tokens) : Option (Text × Text × Tokens) := do
  let (yes,t) ← string (← take [.word "named",.word "?"] ts)
  let (no,t) ← string (← take [.colon] t)
  return (yes,no,← take [.rp,.semi] t)

def direct (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← tagged (← take [.word "eval",.lp] t)
  let some _ := cut s | none
  return (s,← take [.rp,.semi] t)

end JsProof.Test262.FunctionNameFor
