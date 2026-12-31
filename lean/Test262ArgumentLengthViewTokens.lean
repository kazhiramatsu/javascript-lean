import Test262ArgumentLengthViewSlice

/-! The input grammar consumes a single local function declaration and its matching call in each of four disjoint scopes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  if c = '<' then some (.symbol (.word "<"),cs) else FunctionProxyMetadata.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev plain := FunctionProxyMetadata.plain
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "argumentLengthView" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def enterScope (id : String) := take [.word "function",.word id,.lp,.rp,.lc]
def same := take [.word "assert",.dot,.word "sameValue",.lp]
def exitScope (id : String) := take [.rc,.word id,.lp]
def lengthKeyText := ascii "length"

def define (key : Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "arguments",.comma,
    key,.comma,.lc,.word "value",.colon] ts | none
  guard (n ≤ 128)
  return (n,← take [.rc,.rp,.semi] t)

def opening (id : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "var",.word "length",.eq,.str lengthKeyText,.semi] (← enterScope id ts)
  define (.word "length") t

def lengthChecks (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let ⟨.number x,_⟩::t ← take [.word "arguments",.dot,.word "length",.comma] (← same ts) | none
  let t ← same (← take [.rp,.semi] t)
  let ⟨.number y,_⟩::t ← take [.word "arguments",.lb,.word "length",.rb,.comma] t | none
  guard (x ≤ 128 ∧ y ≤ 128)
  return (x,y,← take [.rp,.semi] t)

end JsProof.Test262.ArgumentLengthView
