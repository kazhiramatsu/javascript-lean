import Test262DateTree
import Test262DateInstant

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateInstant

theorem linked :
    initial.dates.heap.Linked ∧ initial.dates.heap.Acyclic :=
  Objects.PrototypeRank.whole (rank := DateTree.level) rfl

theorem same_heap (s : Store) : s.dates.heap = s.time.heap := rfl

#print axioms JsProof.Test262.DateInstant.linked
#print axioms JsProof.Test262.DateInstant.same_heap

end JsProof.Test262.DateInstant
