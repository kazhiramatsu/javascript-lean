import Test262FunctionProxyMetadataHeader

/-! The two checks run against the returned bound function. Borrowing the method avoids any extra read of bind through the proxy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def expected (s : String) (ts : Tokens) : Option (Datum × Tokens) := do
  readValue (← take [.word "bound",.dot,.word s] (← take assertion ts))

def prefixAt (ts : Tokens) : Option (Header × Tokens) := do
  let (entry,t) ← traps ts
  let t ← take [.word "var",.word "bound",.eq,.word "Function",.dot,.word "prototype",
    .dot,.word "bind",.dot,.word "call",.lp,.word "proxy",.rp,.semi] t
  let (name,t) ← expected "name" t
  let (length,t) ← expected "length" t
  return (⟨entry,name,length⟩,t)

def edits (ts : Tokens) : Option (Action × Tokens) := do
  let (field,t) ← fieldOf (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "fun",.comma] ts)
  let (v,t) ← value (← take [.comma,.lc,.word "value",.colon] t)
  return (.edit field v,← take [.rc,.rp,.semi] t)

def checkAt (ts : Tokens) : Option (Action × Tokens) := do
  let ⟨.word s,_⟩::t ← take assertion ts | none
  guard (s = "fun" ∨ s = "bound")
  let (field,t) ← slotOf (← take [.dot] t)
  let (v,t) ← readValue t
  return (.assertion (s == "bound") field v,t)

end JsProof.Test262.FunctionProxyMetadata
