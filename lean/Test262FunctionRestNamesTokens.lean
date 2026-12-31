import Test262FunctionRestNamesRequests

/-! Match exact identifier tokens and use the line bit for every restricted production. Accept a bounded, dense list of natural-number arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def tight : Tokens → Option Tokens
  | ⟨k,false⟩::ts => some (⟨k,false⟩::ts)
  | _ => none

def identifier : Tokens → Option (Name × Tokens)
  | ⟨.word "yield",_⟩::ts => some (.yieldName,ts)
  | ⟨.word "eval",_⟩::ts => some (.evalName,ts)
  | ⟨.word "let",_⟩::ts => some (.letName,ts)
  | _ => none

def naturals : Nat → Tokens → Option (List Nat × Tokens)
  | n+1,⟨.number x,_⟩::ts => do
    if let ⟨.comma,_⟩::t := ts then
      let (xs,t) ← naturals n t
      return (x::xs,t)
    return ([x],← take [.rp] ts)
  | _,_ => none

def argumentsOf (ts : Tokens) : Option (List Nat × Tokens) := do
  if let some rest := take [.rp] ts then return ([],rest)
  naturals 6 ts

def names : Nat → Tokens → Option (List Name × Tokens)
  | n+1,⟨.str s,_⟩::ts => do
    let a ← if s = ascii "yield" then some Name.yieldName
      else if s = ascii "eval" then some Name.evalName
      else if s = ascii "let" then some Name.letName
      else none
    if let ⟨.comma,_⟩::t := ts then
      let (ns,t) ← names n t
      return (a::ns,t)
    return ([a],← take [.rb] ts)
  | _,_ => none

end JsProof.Test262.FunctionRestNames
