import Test262FunctionCapturedThisTransfer

/-! For the final call the declaration g shadows any variable record introduced by the Annex B copy. The closure body resolves f against the with record. Neither lookup reaches the global variable environment, irrespective of that publication. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCapturedThis
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionEvalWithParam (base globalId entry literal receiver)

def tails (web : Bool) : List Record :=
  if web then [.frame 3,.object globalId false] else [.object globalId false]

theorem published_or_local (strict web) :
    Bound .property (tails web) ∧
    Called strict .property (tails web) false (.object objId) ∧
    invoke strict .property (tails web) = some (.object objId) :=
  ⟨recognized ..,called ..,invoked ..⟩

theorem now_or_later {strict name a b x y} (left : Called strict (.parameter name) a true x)
    (right : Called strict (.parameter name) b false y) : x = y :=
  (forced left).trans (forced right).symm

end JsProof.Test262.FunctionCapturedThis
