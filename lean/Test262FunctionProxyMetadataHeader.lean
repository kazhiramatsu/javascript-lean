import Test262FunctionProxyMetadataValues

/-! Only two methods occur in the handler. Both traps bind their parameters explicitly. The get fallback always fails the harness. -/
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

def ownHead (ts : Tokens) : Option ((Text × Datum) × Tokens) := do
  let t ← take [.word "var",.word "proxy",.eq,.word "new",.word "Proxy",.lp,
    .word "function",.lp,.rp,.lc,.rc,.comma,.lc,.word "getOwnPropertyDescriptor",
    .lp,.word "target",.comma,.word "name",.rp,.lc] ts
  let ⟨.str expected,_⟩::t ← take [.word "name",.comma] (← take assertion t) | none
  let t ← tight (← take [.rp,.semi,.word "return"] t)
  let (d,t) ← value (← take [.lc,.word "value",.colon] t)
  let t ← take [.comma,.word "configurable",.colon,.word "true",.rc,.semi,
    .rc,.comma,.word "get",.lp,.word "target",.comma,.word "name",.rp,.lc] t
  return ((expected,d),t)

def branch (s : String) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "if",.lp,.word "name",.word "==",.str (ascii s),.rp,.word "return"] ts
  let (d,t) ← value (← tight t)
  return (d,← take [.semi] t)

def traps (ts : Tokens) : Option (Traps × Tokens) := do
  let ((expected,d),t) ← ownHead ts
  let (length,t) ← branch "length" t
  let (name,t) ← branch "name" t
  let t ← take [.word "false",.comma,.word "true",.rp,.semi,.rc,.rc,.rp] (← take assertion t)
  return (⟨expected,d,length,name⟩,← asi t)

end JsProof.Test262.FunctionProxyMetadata
