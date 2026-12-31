import Test262FunctionQueuedSearchRead

/-! Recognize the sole initializer of doSearch, the callback argument and the unary slice index. Controls may expose the query as an extra own property read by an assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

def launchSearch (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "function",.word "run_test",.lp,.rp,.lc,
    .word "var",.word "tagIds",.eq,.lb,.rb,.semi,.lp,.word "function",
    .word "doSearch",.lp,.word "query",.rp,.lc] ts
  let t ← take [.word "ac",.dot,.word "startSearch",.lp,.word "query",.comma,
    .str [],.comma,.word "null",.comma,.lc] t
  let expose := take [.word "query",.colon,.word "query",.comma] t
  return (expose.isSome,expose.getD t)

def callback (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "onSearchResult",.colon,.word "function",.lp,.rp,.lc,
    .word "var",.word "num",.eq,.word "tagIds",.dot,.word "length",.semi,
    .word "var",.word "timer",.eq,.word "new",.word "Timer",.semi] ts
  let ⟨.number pos,_⟩::t ← take [.word "var",.word "next",.eq,.word "query",
    .dot,.word "slice",.lp] t | none
  return (pos,← take [.rp,.semi] t)

end JsProof.Test262.FunctionQueuedSearch
