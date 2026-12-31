import Test262ArgumentIteratorFramesRead

/-! One group per lexical name at most. An optional external call follows its own group. Every Script token must be consumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)
open JsProof.Test262.Runtime (Tokens Lexeme)

def group (u : Bool) (ts : Tokens) : Option (Group × Tokens) := do
  let t ← take [.word "let",.word (groupName u),.eq,.lb] ts
  let (bs,t) ← entries u 16 t
  let (q,t) ← argsOf u t
  let (other,t) ← foreign u t
  return (⟨q,bs,other⟩,t)

def parse (ts : Tokens) : Option Program := do
  if let some (g,t) := group false ts then
    if t.isEmpty then return [g]
    let (h,[]) ← group true t | none
    return [g,h]
  let (h,[]) ← group true ts | none
  return [h]

def verdict (src : String) : Option Bool := do
  let .ok t := lexAll src | none
  return check (← parse t)

end JsProof.Test262.ArgumentIteratorFrames
