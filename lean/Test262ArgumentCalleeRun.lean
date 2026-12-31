import Test262ArgumentCalleeRead

/-! The optional extension reuses the same bindings and occurs after the earlier observations. No trailing statements or effectful arguments are permitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentCallee
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def decode (ts : Input) : Option Program := do
  let (a,r) ← simple ts
  if r.isEmpty then return .simple a
  return .combined a (← identity r)

def parse (ts : Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts p} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ArgumentCallee
