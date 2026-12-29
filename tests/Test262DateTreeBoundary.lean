import Test262DateTree

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateTree.Boundary
open Objects Objects.PrototypeRank

-- The Temporal fixture's parent index is 1. An own read at index 1
-- succeeds even though the next prototype step would revisit the node.
def looped : Heap Unit := ⟨[{},TemporalBuiltin.Example.box "getTime" 2,{}],()⟩

theorem visible : ∀ call, Get call looped 1 (GeneratorMeta.key "getTime")
    (.object 1) 1 (.normal (.object 2),looped) :=
  fun _ => ⟨_,.own (n := 0) (o := TemporalBuiltin.Example.box "getTime" 2)
    rfl (Object.own_put _ _ _),.data⟩

theorem cycle : ¬looped.Acyclic :=
  fun ok => ok 1 (.edge (n := TemporalBuiltin.Example.box "getTime" 2) rfl rfl)

theorem excluded_loop : check looped level 0 looped.nodes = false := rfl

def missing : Heap Unit := ⟨[{prototype := some 1}],()⟩

theorem excluded_missing : check missing level 0 missing.nodes = false := rfl

#print axioms JsProof.Test262.DateTree.Boundary.visible
#print axioms JsProof.Test262.DateTree.Boundary.cycle
#print axioms JsProof.Test262.DateTree.Boundary.excluded_loop
#print axioms JsProof.Test262.DateTree.Boundary.excluded_missing

end JsProof.Test262.DateTree.Boundary
