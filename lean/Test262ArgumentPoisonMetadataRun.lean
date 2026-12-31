import Test262ArgumentPoisonMetadataRead

/-! Lexical spelling and line checks precede erasure of trivia. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentPoisonMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)
open ThrowerIntrinsic (realm Probed agrees observe)
open PrototypeGuards (Metadata Fields)

def decode (ts : Input) : Option Program := do
  let ((m,f),tail) ← capture (← consume start ts)
  let [.word wanted,.rp,.semi] ← consume (ArgumentCallee.same ++
    [.word "Object",.dot,.word "isFrozen",.lp,.word "ThrowTypeError",.rp,.comma]) tail | none
  return ⟨m,f,← PrototypeGuards.bool wanted⟩

def parse (ts : Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts p} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ArgumentPoisonMetadata
