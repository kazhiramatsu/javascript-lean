import Test262FunctionCapturedThisBlock

/-! Require exact matching parameter and use sites. Explicit semicolons avoid ambiguous statement boundaries and the restricted return productions are checked even through comments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCapturedThis
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionEvalWithParam (base globalId entry literal receiver)

abbrev piece := FunctionProxyMetadata.piece
abbrev scheme := FunctionProxyMetadata.scheme
abbrev plain := FunctionProxyMetadata.plain
abbrev lexAll := FunctionProxyMetadata.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionProxyMetadata.lexed spelling ok

structure Case where
  useF : Bool
  escape : Bool
  expected : V
  deriving Lean.ToExpr

structure Program where
  strict : Bool
  flat : Case
  upvar : Case
  expected : V
  deriving Lean.ToExpr

def same (id : String) : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp,.word id,.lp]

def declaration (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "function",.word "strictThis",.lp,.rp,.lc] ts
  let (strict,t) := match take [.str (ascii "use strict"),.semi] t with
    | some t => (true,t)
    | none => (false,t)
  let t ← tight (← take [.word "return"] t)
  return (strict,← take [.word "this",.semi,.rc] t)

def given (canObj : Bool) : Tokens → Option (V × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "globalThis",_⟩::t => some (.object globalId,t)
  | ⟨.word "obj",_⟩::t => if canObj then some (.object objId,t) else none
  | _ => none

def nested (helperName arg : String) (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.word "function",.word helperName,.lp,.rp,.lc,.word "return"] ts)
  take [.word arg,.lp,.rp,.semi,.rc] t

end JsProof.Test262.FunctionCapturedThis
