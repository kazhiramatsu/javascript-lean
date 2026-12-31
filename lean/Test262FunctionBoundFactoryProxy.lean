import Test262FunctionBoundFactoryCalls
import ObjectCallConstruct

/-! EvaluateNew checks the precise layered construction capability before entering any target body. Ordinary calls still reach Math.sin. -/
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

def constructors (k : Layer) : CallSequence.Constructors Unit where
  enabled _ i := decide (i = k.id) && k.kind.constructor
  build _ _ _ _ := none

def Rejected (k : Layer) :=
  CallSequence.Constructed (constructors k) ready
    (fun h => some (.normal (.object k.id),h)) [] (.typeError,ready)

theorem nonconstructor (k : Layer) :
    k.kind.constructor = false ∧ Rejected k := by
  have no := Bool.eq_false_iff.mpr
    (fun (e : k.kind.constructor = true) => blocked k (ClassDefinition.constructor_iff.mp e))
  refine ⟨no,CallSequence.construct_iff.mp ?_⟩
  cases k <;> rfl

def Available (k : Layer) :=
  eligible ready k.id = true ∧ callIt k = some (.normal (.primitive (.number .nan)),ready) ∧
    ¬ Constructible k.kind ∧ Rejected k

theorem capabilities (k : Layer) : Available k :=
  ⟨by cases k <;> rfl,invoked k,blocked k,(nonconstructor k).2⟩

end JsProof.Test262.FunctionBoundFactory
