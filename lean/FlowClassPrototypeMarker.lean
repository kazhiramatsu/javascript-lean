import FlowClassLineage
import FlowFiniteSearch

/-! In a proof-local copy of the heap retain every link, and mark just the
    nodes whose *next* link reaches the destination. One step of ordinary
    property search then consumes exactly one prototype edge, even when
    the destination is not allocated or occurs on a cycle. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PrototypeGraph
open Objects
variable {S : Type} {h : Heap S} {i j : ObjectId} {o : Objects.Object}

def sentinel : Descriptor := .fresh .undef

def markLink (j : ObjectId) (o : Objects.Object) : Objects.Object :=
  {prototype := o.prototype,
   properties := if o.prototype = some j then [(.string [],sentinel)] else []}

def marked (h : Heap S) (j : ObjectId) : Heap S :=
  {h with nodes := h.nodes.map (markLink j)}

theorem marked_node (h : Heap S) (i j : ObjectId) :
    (marked h j).node i = (h.node i).map (markLink j) := by
  obtain ⟨nodes,s⟩ := h
  induction nodes generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

theorem mark_own (o : Objects.Object) (j : ObjectId) :
    (markLink j o).own (.string []) = if o.prototype = some j then some sentinel else none := by
  rw [markLink]
  by_cases eq : o.prototype = some j
  · rw [ite_eq_left eq,ite_eq_left eq]
    rfl
  rw [ite_eq_right eq,ite_eq_right eq]
  rfl

def Seek (h : Heap S) (i j : ObjectId) (n : Nat) :=
  ∃ k, Search (marked h j) i (.string []) n (some ⟨k,sentinel⟩)

theorem mark_hit (node : h.node i = some o) (up : o.prototype = some j) :
    Seek h i j 1 := by
  refine ⟨i,.own (o := markLink j o) ?_ ?_⟩
  · rw [marked_node,node]; rfl
  rw [mark_own,ite_eq_left up]

theorem marked_path (path : Reach h i j) : ∃ n, Seek h i j n := by
  induction path with
  | edge node up => exact ⟨_,mark_hit node up⟩
  | @step i v k j node up _ ih =>
    by_cases same : v.prototype = some j
    · exact ⟨_,mark_hit node same⟩
    obtain ⟨_,_,more⟩ := ih
    have here : (marked h j).node i = some (markLink j v) := by
      rw [marked_node,node]; rfl
    exact ⟨_,_,.parent here ((mark_own ..).trans (ite_eq_right same)) up more⟩

end JsProof.Flow.PrototypeGraph
