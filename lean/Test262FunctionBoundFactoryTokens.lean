import Test262FunctionBoundFactoryLex

/-! Numeric elements are parsed independently on both sides of each assertion. Array holes, trailing separators and oversized literals are outside the fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def more : Nat → Tokens → Option (List Nat × Tokens)
  | n+1,⟨.comma,_⟩::⟨.number x,_⟩::t => do
    guard (x ≤ 9007199254740991)
    let (xs,u) ← more n t
    return (x::xs,u)
  | _,t => some ([],t)

def list (ts : Tokens) : Option (List Nat × Tokens) := do
  let t ← take [.lb] ts
  if let some u := take [.rb] t then return ([],u)
  let ⟨.number x,_⟩::t := t | none
  guard (x ≤ 9007199254740991)
  let (xs,u) ← more 3 t
  return (x::xs,← take [.rb] u)

def exampleAt (iterable : Bool) (ts : Tokens) : Option (Example × Tokens) := do
  let t ← take (compareCall (if iterable then "from" else "of")) ts
  let (xs,t) ← if iterable then do list (← take [.comma] t) else more 4 t
  let (want,t) ← list (← take [.rp,.comma] t)
  return (⟨xs,want⟩,← take [.rp,.semi] t)

end JsProof.Test262.FunctionBoundFactory
