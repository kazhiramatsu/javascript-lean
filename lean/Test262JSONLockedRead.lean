import Test262JSONLockedRun

/-! Require the descriptor key string and the second equality
test to name the same property. Neither the JSON data nor the
expected values determine a branch of the interpreter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONLocked
open JSONInspection
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)

abbrev lexAll := JSONReviver.lexAll

def returnValue : Reader JSONDirect.Literal
  | .semi :: ts => some (.plain .undef,ts)
  | ts => do
    let (lit,.semi :: rest) ← JSONDirect.literal ts | none
    return (lit,rest)

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (p,ts) ← params (← JSONReviver.separated tokens)
  let (trigger,ts) ← condition p.key ts
  let .str target :: ts ← consume [.lc,.word "Object",.dot,.word "defineProperty",.lp,
    .word "this",.comma] ts | none
  let ts ← consume [.comma,.lc,.word "configurable",.colon,.word "false",.rc,.rp,.semi,.rc] ts
  let (subject,.word "return" :: ts) ← condition p.key ts | none
  guard (subject = target)
  let (reply,ts) ← returnValue ts
  let ts ← complete p ts
  let claims ← queries p.result (ts.length+1) ts
  guard (!claims.isEmpty)
  return ⟨p.body,trigger,target,reply,claims⟩

end JsProof.Test262.JSONLocked
