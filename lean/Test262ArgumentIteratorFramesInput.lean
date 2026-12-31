import Test262ArgumentIteratorFramesTokens

/-! The array literal and the matching for-of statement form a sealed lexical group. Parameter and loop names have distinct roles. The only bracketed binding is the first element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)
open JsProof.Test262.Runtime (Tokens Lexeme)

def groupName (u : Bool) := if u then "unmapped" else "mapped"
def realmName (u : Bool) := if u then "g2" else "g1"

def header (u : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp] ts
  let t ← take (if u then [.lb,.word "a",.rb] else [.word "a"]) t
  take [.comma,.word "b",.comma,.word "c",.rp,.lc] t

def argsOf (u : Bool) (ts : Tokens) : Option (Actuals × Tokens) := do
  let t ← take [.word "for",.lp,.word "let",.word "f",.word "of",.word (groupName u),.rp,
    .lc,.word "f",.lp] ts
  let t ← take (if u then [.lb] else []) t
  let (a,t) ← natural t
  let t ← take (if u then [.rb,.comma] else [.comma]) t
  let (b,t) ← natural t
  let (c,t) ← natural (← take [.comma] t)
  return (⟨u,a,b,c⟩,← take [.rp,.semi,.rc] t)

def assertion (f : String) : List Lexeme := [.word "assert",.dot,.word f,.lp]
def same := assertion "sameValue"
def compare := assertion "deepEqual"
def stop : List Lexeme := [.rp,.semi]
def sym : List Lexeme := [.word "Symbol",.dot,.word "iterator"]
def member : List Lexeme := [.word "arguments",.lb] ++ sym ++ [.rb]
def method : List Lexeme := [.word "Array",.dot,.word "prototype",.lb] ++ sym ++ [.rb]

def foreign (u : Bool) (ts : Tokens) : Option (Option Eval × Tokens) := do
  let ⟨.word "var",_⟩::tail := ts | return (none,ts)
  let g := realmName u
  let t ← take ([.word g,.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi] ++ same ++ [.word g,.dot,.word "eval",.lp]) tail
  let ⟨.str (65536::s),_⟩::t := t | none
  guard (s = ascii (template u))
  let (expected,t) ← text (← take [.rp,.comma] t)
  return (some ⟨s,expected⟩,← take stop t)

end JsProof.Test262.ArgumentIteratorFrames
