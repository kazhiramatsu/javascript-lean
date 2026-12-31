import Test262FunctionNameAssignmentSyntax

/-! Distinguish a parenthesized target, logical RHS with and without mandatory arrow grouping, object members and reuse via an array. Every body consumes all tokens. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

def grouped (ts : Tokens) : Option Script := do
  let t ← take [.word "var",.word "inParen",.semi,.lp,.word "inParen",.rp,.eq,
    slot,.semi] ts
  let (q,[]) ← inspect .paren [.word "inParen"] t | none
  return [q]

def conjunction (arrow : Bool) (ts : Tokens) : Option Script := do
  let t ← take [.word "var",.word "a",.eq,.word "true",.both] ts
  let t ← take (if arrow then [.lp,slot,.rp,.semi] else [slot,.semi]) t
  let (q,[]) ← inspect .logical [.word "a"] t | none
  return [q]

def members (ts : Tokens) : Option Script := do
  let prop : List Lexeme := [.word "obj",.dot,.word "prop"]
  let literal : List Lexeme := [.word "obj",.lb,.str (FunctionMetadata.ascii "literal"),.rb]
  let t ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi] ts
  let (a,t) ← inspect .prop prop (← take (prop ++ [.eq,slot,.semi]) t)
  let (b,[]) ← inspect .literal literal (← take (literal ++ [.eq,slot,.semi]) t) | none
  return [a,b]

def copies (ts : Tokens) : Option Script := do
  let t ← take [.word "var",.word "tmp",.eq,.lb,slot,.rb,.semi] ts
  let atZero : List Lexeme := [.word "tmp",.lb,.number 0,.rb]
  let (a,t) ← inspect .element atZero t
  let t ← take ([.word "var",.word "assignment",.semi,.word "assignment",.eq] ++
    atZero ++ [.semi]) t
  let (b,[]) ← inspect .copy [.word "assignment"] t | none
  return [a,b]

def variableDecl (ts : Tokens) : Option Script := do
  let (a,[]) ← assigned .varDecl "varDecl" (← take [.word "var"] ts) | none
  return [a]

def lexicalDecl (ts : Tokens) : Option Script := do
  let (a,t) ← assigned .lexical "lexical" (← take [.word "let"] ts)
  let (b,[]) ← assigned .constant "constLexical" (← take [.word "const"] t) | none
  return [a,b]

end JsProof.Test262.FunctionNameAssignment
