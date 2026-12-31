import Test262FunctionBoundFactoryTokens

/-! Check the plain call, expected error constructor, empty argument list and complete program suffix. -/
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

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← exampleAt true (← start ts)
  let (args,t) ← exampleAt false t
  let t ← take [.word "obj",.lp,.rp,.semi,.word "assert",.dot,.word "throws",.lp] t
  let (isType,t) ← if let some u := take [.word "TypeError"] t then some (true,u)
    else do pure (false,← take [.word "RangeError"] t)
  let t ← tight (← take [.comma,.lp,.rp] t)
  let [] ← take [.arrow,.word "new",.word "obj",.rp,.semi,.rc] t | none
  return ⟨xs,args,isType⟩

end JsProof.Test262.FunctionBoundFactory
