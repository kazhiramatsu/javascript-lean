import Test262TemporalInvalidRealm
import ObjectHasInstance

/-!
The receiver is a fresh ordinary Temporal instance. Obtain the actual
constructor and its prototype in the same realm, then prove that
OrdinaryHasInstance succeeds on the first prototype edge.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalInstance
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Live)
open GeneratorMeta (key)
variable {S : Type} {w : World S} {r : Realm} {s : Site} {i : ObjectId}

def ordinary (r : Realm) (call : Calls S) : HasInstance.Ops S where
  callable _ := r.calls
  target _ _ := none
  delegate _ _ _ := none
  prototype h c := Objects.get call h c (key "prototype") (.object c) 1
  walk := HasInstance.ordinaryWalk

def Tested (r : Realm) (w : World S) (family : Family) (i : ObjectId) :=
  IntrinsicOwn.Reads w.heap r.root (key family.name) (.object r.ctor) ∧
    ∀ call, HasInstance.ResultOf (ordinary r call) w.heap (.object r.ctor) (.object i)
      (.normal true,w.heap)

theorem tested (live : Live r s w) (callable : r.calls r.ctor = true)
    (node : w.heap.node i = some {prototype := some (r.prototype s.family)}) : Tested r w s.family i := by
  have lookup := IntrinsicOwn.HasSlot.read live.second
  refine ⟨IntrinsicOwn.HasSlot.read live.first,?_⟩
  intro call
  apply HasInstance.run_iff.mp
  have route : HasInstance.route (ordinary r call) w.heap (.object r.ctor) (.object i) =
      .inspect r.ctor i := by
    simp only [HasInstance.route,ordinary,callable,ite_true]
  have proto : (ordinary r call).prototype w.heap r.ctor =
      some (.normal (.object (r.prototype s.family)),w.heap) := Objects.get_iff.mp (lookup call)
  rw [HasInstance.run,route]
  dsimp only
  rw [proto]
  change HasInstance.ordinaryWalk w.heap i (r.prototype s.family) = _
  have link : Lineage.contains w.heap i (r.prototype s.family) = some true := by
    rw [Lineage.contains,node]
    have lt := Heap.node_lt node
    cases size : w.heap.nodes.length with
    | zero => rw [size] at lt; cases lt
    | succ m =>
      change Prototypes.walk _ _ (some _) (m+1) = _
      rw [Prototypes.walk,ite_eq_left rfl]
  rw [HasInstance.ordinaryWalk,link]
  rfl

end JsProof.Test262.TemporalInstance
