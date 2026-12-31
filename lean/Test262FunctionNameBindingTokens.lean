import Test262FunctionNameBindingTransfer

/-! The outer reader keeps template text intact. Each generated source gets an independent lex and parse. Empty input patterns are fixed and eval strings never supply an alternate callee. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

open FunctionNameFor (routine outside branch direct form)

abbrev piece := FunctionNameFor.piece
abbrev scheme := FunctionNameFor.scheme
abbrev plain := FunctionNameFor.plain
abbrev lexAll := FunctionNameFor.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionNameFor.lexed spelling ok

def Site.opening : Site → List Lexeme
  | .field => [.lc]
  | .element => [.lb]
  | .parameter => []

def Site.closing : Site → List Lexeme
  | .field => [.rc]
  | .element => [.rb]
  | .parameter => []

def Site.empty (k : Site) := k.opening ++ k.closing

def Site.routine : Site → String
  | .field => "testAssignmentProperty"
  | .element => "testAssignmentElement"
  | .parameter => "testSingleNameBinding"

def defaulted (k : Site) (t : Tokens) : Option (Form × Tokens) := do
  let t ← take (k.opening ++ [.word k.name,.eq]) t
  let (f,t) ← form t
  return (f,← take k.closing t)

def parameterBody (k : Site) (ts : Tokens) : Option Form := do
  let t ← take [.lp,.word "function",.lp] ts
  let (f,t) ← defaulted k t
  let t ← tight (← take [.rp,.lc,.word "return"] t)
  let [] ← take [.word k.name,.semi,.rc,.rp] t | none
  return f

def scanned (body : Text) :=
  Numeral.Scanner.Stream.scan piece (body.length+1) false (body.map Char.ofNat)

structure Assertion where
  yes : Text
  no : Text
  deriving Repr, Lean.ToExpr

def Assertion.expected (q : Assertion) (x : Sample) := if x.named then q.yes else q.no

def varBody (k : Site) (t : Tokens) : Option (Form × Assertion) := do
  guard (k != .parameter)
  let (f,t) ← defaulted k (← take [.word "var"] t)
  let t ← take ([.eq] ++ k.empty ++ [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word k.name,.dot,.word "name",.comma]) t
  let (yes,no,[]) ← branch t | none
  return (f,⟨yes,no⟩)

end JsProof.Test262.FunctionNameBinding
