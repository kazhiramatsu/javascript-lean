import Test262FunctionBoundFactoryFamily

/-! Function.prototype.bind is inherited. The final wrapper gets its target's metadata by forwarding through an empty handler. -/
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

def Has (h : Store) (id : ObjectId) (k : String) (j : ObjectId) :=
  Get FunctionSurface.call h id (key k) (.object id) 4 (.normal (.object j),h)

def Created :=
  Has originals 6 "sin" 5 ∧ Has originals 5 "bind" 2 ∧
  Objects.BoundMetadata.Bound FunctionSurface.call 5 0 originals (.normal 7,one) ∧
  Objects.BoundMetadata.Bound FunctionSurface.call 5 0 one (.normal 8,two) ∧
  links both 10 = .live 8 9 ∧ links both 12 = .live 5 11 ∧
  Has both 4 "prototype" 1 ∧ Has both 1 "bind" 2 ∧ Has both 2 "call" 3 ∧
  BoundTransport.Bound operations 12 0 both (.normal 13,ready)

theorem created : Created :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,
    Objects.BoundMetadata.bind_iff.mp (by rfl'),
    Objects.BoundMetadata.bind_iff.mp (by rfl'),rfl,rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    BoundTransport.bind_iff.mp (by rfl')⟩

inductive Layer where
  | bound | proxyBound | boundProxy
  deriving DecidableEq

def Layer.id : Layer → Nat
  | .bound => 7
  | .proxyBound => 10
  | .boundProxy => 13

def Layer.kind : Layer → Callable
  | .bound => .bound (.nonConstructor .method)
  | .proxyBound => .proxy (.bound (.nonConstructor .method))
  | .boundProxy => .bound (.proxy (.nonConstructor .method))

theorem blocked (k : Layer) : ¬ Constructible k.kind := by
  cases k <;> intro bad <;> cases ClassDefinition.constructor_iff.mpr bad

end JsProof.Test262.FunctionBoundFactory
