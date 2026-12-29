import Test262TemporalDurationGraph

namespace JsProof.Test262.PrototypeAllocation
open Objects

-- The existing parent has a larger index. Graph validity does not
-- depend on the prefix order in which this snapshot was serialized.
def initial : Heap Unit := ⟨[{prototype := some 1},{}],()⟩

def rank (i : ObjectId) := if i = 0 then 1 else 0

theorem forward :
    let h := (initial.allocate {prototype := some 0}).2
    h.Linked ∧ h.Acyclic := by
  have graph : initial.Linked ∧ initial.Acyclic := PrototypeRank.whole (rank := rank) rfl
  have live : initial.Valid (some 0) := ⟨{prototype := some 1},rfl⟩
  exact ⟨graph.1.allocate live,graph.2.allocate graph.1 live⟩

theorem invalid :
    ¬ (initial.allocate {prototype := some 2}).2.Acyclic :=
  fun ok => ok 2 (.edge (n := {prototype := some 2}) rfl rfl)

theorem dangling :
    ¬ (initial.allocate {prototype := some 3}).2.Linked := by
  intro linked
  obtain ⟨_,hit⟩ := linked 2 {prototype := some 3} rfl
  cases hit

end JsProof.Test262.PrototypeAllocation

#print axioms JsProof.Objects.Heap.allocation_node
#print axioms JsProof.Objects.Heap.Valid.after
#print axioms JsProof.Objects.Heap.allocated_parent
#print axioms JsProof.Objects.Heap.Linked.allocate
#print axioms JsProof.Objects.Reach.old_target
#print axioms JsProof.Objects.Reach.before
#print axioms JsProof.Objects.Heap.Acyclic.allocate
#print axioms JsProof.Objects.Temporal.World.Coherent.push
#print axioms JsProof.Objects.Temporal.World.Coherent.create
#print axioms JsProof.Test262.TemporalDurationString.Example.coherent
#print axioms JsProof.Test262.TemporalDurationString.Make.coherent
#print axioms JsProof.Test262.TemporalDurationString.Converted.coherent
#print axioms JsProof.Test262.TemporalDurationString.Invocation.coherent
#print axioms JsProof.Test262.TemporalDurationString.Answer.coherent
#print axioms JsProof.Test262.TemporalDurationString.Runs.coherent
#print axioms JsProof.Test262.TemporalDurationString.certify
#print axioms JsProof.Test262.TemporalDurationOperand.Performed.coherent
#print axioms JsProof.Test262.TemporalDurationOperand.Runs.coherent
#print axioms JsProof.Test262.TemporalDurationOperand.certify
#print axioms JsProof.Test262.PrototypeAllocation.forward
#print axioms JsProof.Test262.PrototypeAllocation.invalid
#print axioms JsProof.Test262.PrototypeAllocation.dangling
