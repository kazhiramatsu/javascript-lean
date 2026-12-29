import Test262IteratorProposalInfiniteSource

/-! Each request makes a fresh ordinary iterator result. Appending it
does not invalidate the inherited generator return method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalInfinite
open Objects
open IteratorTrace (root)
open IteratorCrossBrand (genProto leaveFn)
open Assignment.Closing (Closed returnKey)

def Linked (h : Memory) :=
  Search h id returnKey 3 (some ⟨genProto,IteratorPlan.hidden leaveFn⟩) ∧ 3 ≤ h.nodes.length

theorem initial_link : Linked home := ⟨search_iff.mpr rfl,by decide⟩

theorem preserve {S : Type} {h t : Heap S}
    (keep : ∀ i o, h.node i = some o → t.node i = some o)
    {i k n hit} (path : Search h i k n hit) : Search t i k n hit := by
  induction path with
  | own atNode value => exact .own (keep _ _ atNode) value
  | missing atNode value rootNode => exact .missing (keep _ _ atNode) value rootNode
  | parent atNode value parentNode _ ih => exact .parent (keep _ _ atNode) value parentNode ih

variable {h : Memory}

theorem link (ok : Linked h) : Linked (emitted h).2 := by
  have fresh := IteratorResult.created (resumed h) root (num h.extra.count) false
  have later : h.nodes.length < (emitted h).2.nodes.length := Heap.node_lt fresh.2.1
  exact ⟨preserve (h := h) fresh.2.2.1 ok.1,Nat.le_trans ok.2 (Nat.le_of_lt later)⟩

theorem moved (live : h.extra.closed = false) (safe : h.extra.count ≤ 2^53) :
    Iteration.Moved hooks true record h (.item (num h.extra.count),(emitted h).2) := by
  have fresh := IteratorResult.created (resumed h) root (num h.extra.count) false
  have fuel : 1 ≤ (emitted h).2.nodes.length :=
    Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Heap.node_lt fresh.2.1)
  have reads := fresh.reads hooks.call
  have call : next h = (.normal (.object (emitted h).1),(emitted h).2) := by
    rw [next,live,Nat.min_eq_left safe]
    rfl
  refine .yielded (obj := (emitted h).1) (s := (emitted h).2) (t := (emitted h).2) ?_ ?_ ?_
  · have actual : Keyed.Constructor.call hooks h record.iterator [] record.method =
        (.normal (.object (emitted h).1),(emitted h).2) := call
    rw [Iteration.advance,actual]
  · have checked : Get hooks.call (emitted h).2 (emitted h).1 Keyed.Constructor.doneKey
        (.object (emitted h).1) (emitted h).2.nodes.length
        (.normal (.primitive (.flag false)),(emitted h).2) := reads.2.mono fuel
    rw [Iteration.done,Iteration.read,get_iff.mp checked]
    rfl
  · have picked : Get hooks.call (emitted h).2 (emitted h).1 Keyed.Constructor.valueKey
        (.object (emitted h).1) (emitted h).2.nodes.length
        (.normal (num h.extra.count),(emitted h).2) := reads.1.mono fuel
    change Iteration.read hooks Keyed.Constructor.valueKey (emitted h).2 (emitted h).1 = _
    rw [Iteration.read,get_iff.mp picked]
    rfl

theorem closing (ok : Linked h) :
    Closed hooks h record.iterator (.normal Iteration.Proposal.Notice.found)
      (.normal .found,(leave h).2) :=
  ⟨(.normal (.object leaveFn),h),⟨_,ok.1.mono ok.2,.data⟩,rfl⟩

end JsProof.Test262.IteratorProposalInfinite
