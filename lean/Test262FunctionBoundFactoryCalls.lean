import Test262FunctionBoundFactoryCreate

/-! No arguments to Math.sin supply undefined, whose numeric image is NaN. The special-case rule determines the exact result without a host approximation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

open BoundForward (Binding Call)

def toSin : Call Unit := fun h i _ args => do
  guard (i = 5 ∧ args = [])
  let n ← MathExact.compute [] (.special .sin)
  return (.normal (.primitive (.number n)),h)

def direct : Binding := ⟨5,.primitive .null,[]⟩
def outer : Binding := ⟨12,.undef,[]⟩

def terminal : Call Unit := fun h i self args =>
  if i = 8 then direct.invoke toSin h self args else toSin h i self args

def machine : Proxies.Forward.Machine Unit where
  links := links
  getApply := lookup "apply"
  getConstruct := lookup "construct"
  call := terminal
  build _ _ _ _ := none
  trap _ _ _ _ := none
  arrayPrototype := 0

def callIt : Layer → Option (Outcome Unit V)
  | .bound => direct.invoke toSin ready .undef []
  | .proxyBound => Proxies.Forward.call machine 2 ready 10 .undef []
  | .boundProxy => outer.invoke (Proxies.Forward.call machine 2) ready .undef []

theorem invoked (k : Layer) :
    callIt k = some (.normal (.primitive (.number .nan)),ready) := by
  cases k <;> rfl'

end JsProof.Test262.FunctionBoundFactory
