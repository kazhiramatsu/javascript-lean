import Test262FunctionQueuedSearchResult

/-! The only invocation inside notify is doSearch(next), without a line terminator after return. The only loop is the enumeration of the timer queue. -/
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

def notificationBody (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "timer",.dot,.word "initWithCallback",.lp,.lc,
    .word "notify",.colon,.word "function",.lp,.rp,.lc,.word "return"] ts
  let t ← take [.word "doSearch",.lp,.word "next",.rp,.semi,.rc,.rc,.rp,.semi] (← tight t)
  let ⟨.str q,_⟩::t ← take [.rc,.rc,.rp,.semi,.rc,.rp,.lp] t | none
  return (q,← take [.rp,.semi,.rc] t)

def loop (ts : Tokens) : Option Tokens := do
  let t ← take [.word "run_test",.lp,.rp,.semi,.word "later",.dot,.word "onSearchResult",
    .lp,.rp,.semi,.word "for",.lp,.word "var",.word "i",.word "in",
    .word "Timer",.dot,.word "q",.rp] ts
  take [.word "Timer",.dot,.word "q",.lb,.word "i",.rb,.dot,.word "notify",.lp,.rp,.semi] t

def queryCheck (expose : Bool) (ts : Tokens) : Option (Option Text × Tokens) := do
  if !expose then return (none,ts)
  let ⟨.str want,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "later",.dot,.word "query",.comma] ts | none
  return (some want,← take [.rp,.semi] t)

end JsProof.Test262.FunctionQueuedSearch
