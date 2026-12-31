import Test262FunctionCapturedThisTokens

/-! A returned helper is called once outside. An immediately invoked helper contributes its result to the assertion directly. -/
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

def localCall (id : String) (ts : Tokens) : Option (Case × Tokens) := do
  let ⟨.word x,_⟩::t ← take [.word "function",.word id,.lp] ts | none
  guard (x = "f" ∨ x = "g")
  let t ← nested "h" x (← take [.rp,.lc] t)
  let t ← take [.word "h"] (← tight (← take [.word "return"] t))
  let (escape,t) := match take [.lp,.rp] t with
    | some u => (false,u)
    | _ => (true,t)
  let t ← take (same id) (← take [.semi,.rc] t)
  let t ← take [.word "strictThis",.rp] t
  let t ← if escape then take [.lp,.rp] t else some t
  let (expected,t) ← given false (← take [.comma] t)
  return (⟨decide (x = "f"),escape,expected⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (strict,t) ← declaration ts
  let (a,t) ← localCall "flat" t
  let (b,t) ← localCall "upvar" t
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "f",.colon,.word "strictThis",.rc,.semi,
    .word "with",.lp,.word "obj",.rp,.lc] t
  let t ← take (same "g") (← nested "g" "f" t)
  let (expected,t) ← given true (← take [.rp,.comma] t)
  let [] ← take [.rp,.semi,.rc] t | none
  return ⟨strict,a,b,expected⟩

end JsProof.Test262.FunctionCapturedThis
