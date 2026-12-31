import Test262FunctionQueuedSearchCallback

/-! Exhaust the complete script, including the unused object with two inert methods and the passive diagnostic string. -/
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

def parse (ts : Tokens) : Option Program := do
  let (actual,expected,t) ← status ts
  let (expose,t) ← launchSearch (← setupSearch (← setupTimer t))
  let (pos,t) ← callback t
  let (q,t) ← notificationBody t
  let (extra,t) ← queryCheck expose (← loop t)
  assertion t
  return ⟨actual,expected,q,pos,extra⟩

end JsProof.Test262.FunctionQueuedSearch
