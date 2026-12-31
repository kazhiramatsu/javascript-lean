import Test262FunctionMembershipSuffix

/-! Each optional declaration block is consumed at most once. Only isolated direct comparisons may repeat. Reject empty or partially consumed scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def series : List Reader → Tokens → Option Program
  | [],[] => some []
  | [],_ => none
  | p::ps,ts => do
    if let some (x,t) := p ts then return x :: (← series ps t)
    series ps ts

def parse (ts : Tokens) : Option Program := do
  let tests ← series ([first,customBlock,newBlock,loops] ++ List.replicate 16 directTest ++
    [wrappersTest,propertyTest,proxyTest]) ts
  guard (!tests.isEmpty)
  return tests

end JsProof.Test262.FunctionMembership
