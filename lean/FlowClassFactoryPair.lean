import FlowClassBorrowRead
import ObjectStringFactory

/-! Allocate the function first and then its public prototype. Each allocation is a separate heap change. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ConstructorPair
open Objects
open Objects.Strings.Factory
open Test262.BoxedMethod.MethodFlow (fire dispatches)
open Linear (machine emit effect)
variable {S : Type}

abbrev Code (S : Type) := Linear.Code (Heap S)

def pair (keys : Keys) (root : ObjectId) : Code S (ObjectId × ObjectId) :=
  .read fun h =>
    (emit (fun t => t.allocate (functionNode keys (h.nodes.length + 1)))).bind fun fn =>
    (emit (fun t => t.allocate (prototypeNode keys root fn))).bind fun p =>
    .done (fn,p)

theorem pair_iff {keys root fn p} {h t : Heap S} :
    Runs machine (pair keys root) h (fn,p) t ↔ declare keys root h = (fn,p,t) := by
  rw [Linear.runs_iff]
  constructor
  · intro ok
    change some (((declare keys root h).1,(declare keys root h).2.1),
      (declare keys root h).2.2) = some ((fn,p),t) at ok
    cases ok
    rfl
  intro hit
  cases hit
  rfl

theorem paired {keys root fn p} {h t : Heap S}
    (step : Runs machine (pair keys root) h (fn,p) t) :
    h.node fn = none ∧ fn ≠ p ∧ t.node fn = some (functionNode keys p) ∧
    t.node p = some (prototypeNode keys root fn) :=
  linked (pair_iff.mp step)

end JsProof.Flow.ConstructorPair
