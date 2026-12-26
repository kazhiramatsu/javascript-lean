import ObjectBounds

/-! Ordinary prototype traversal for [[SetPrototypeOf]]. Prototype chains
in this profile are entirely ordinary. The traversal can also terminate
on a first encounter with the proposed receiver, without reading that
receiver's current prototype. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Prototypes
variable {S : Type} {h : Heap S} {i j k : ObjectId} {o : Object}
  {proto : Option ObjectId} {fuel : Nat} {hit : Bool}

def leads (h : Heap S) (proto : Option ObjectId) (target : ObjectId) : Prop :=
  ∃ i, proto = some i ∧ (i = target ∨ Reach h i target)

theorem reach_trans (a : Reach h i j) (b : Reach h j k) : Reach h i k := by
  induction a with
  | edge node link => exact .step node link b
  | step node link _ ih => exact .step node link (ih b)

theorem walk_step (node : h.node i = some o) (other : i ≠ j) :
    leads h (some i) j ↔ leads h o.prototype j := by
  constructor
  · rintro ⟨_,eq,same | path⟩
    · cases eq; exact False.elim (other same)
    · cases eq
      cases path with
      | edge found link =>
        cases Option.some.inj (node.symm.trans found)
        exact ⟨_,link,.inl rfl⟩
      | step found link _tail =>
        cases Option.some.inj (node.symm.trans found)
        exact ⟨_,link,.inr _tail⟩
  · rintro ⟨_,link,same | path⟩
    · cases same
      exact ⟨_,rfl,.inr (.edge node link)⟩
    · exact ⟨_,rfl,.inr (.step node link path)⟩

def walk (h : Heap S) (target : ObjectId) : Option ObjectId → Nat → Option Bool
  | none, _ => some false
  | some _, 0 => none
  | some i, n+1 => if i = target then some true else
    (h.node i).bind fun o => walk h target o.prototype n

theorem walk_iff (ok : walk h i proto fuel = some hit) : hit = true ↔ leads h proto i := by
  induction fuel generalizing proto with
  | zero =>
    cases proto with
    | none =>
      cases ok
      refine ⟨fun bad => (by cases bad),?_⟩
      rintro ⟨_,bad,_⟩
      cases bad
    | some => cases ok
  | succ n ih =>
    cases proto with
    | none =>
      cases ok
      refine ⟨fun bad => (by cases bad),?_⟩
      rintro ⟨_,bad,_⟩
      cases bad
    | some j =>
      rw [walk] at ok
      by_cases eq : j = i
      · rw [ite_eq_left eq] at ok
        cases ok
        exact ⟨fun _ => ⟨_,rfl,.inl eq⟩,fun _ => rfl⟩
      · rw [ite_eq_right eq] at ok
        cases node : h.node j with
        | none => rw [node] at ok; cases ok
        | some o =>
          rw [node] at ok
          exact (ih (proto := o.prototype) ok).trans (walk_step node eq).symm

-- Erasing properties leaves exactly the same prototype graph. Existing
-- lookup totality on this projection bounds the traversal without making
-- assumptions about the keys present on the real objects.
private def clear (o : Object) : Object := {o with properties := []}
private def bare (h : Heap S) : Heap S := {h with nodes := h.nodes.map clear}

private theorem node_bare (h : Heap S) (j : ObjectId) :
    (bare h).node j = (h.node j).map clear := by
  obtain ⟨nodes,extra⟩ := h
  induction nodes generalizing j with
  | nil => rfl
  | cons head tail ih => cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem from_bare {n : Object} (hit : (bare h).node j = some n) :
    ∃ original, h.node j = some original ∧ n = clear original := by
  rw [node_bare] at hit
  cases source : h.node j with
  | none => rw [source] at hit; cases hit
  | some x =>
    rw [source] at hit
    cases hit
    exact ⟨_,rfl,rfl⟩

private theorem valid_bare (valid : h.Valid proto) : (bare h).Valid proto := by
  cases proto with
  | none => trivial
  | some i =>
    obtain ⟨o,hit⟩ := valid
    exact ⟨clear o,by rw [node_bare,hit]; rfl⟩

private theorem linked_bare (linked : h.Linked) : (bare h).Linked := by
  intro i n hit
  obtain ⟨o,found,rfl⟩ := from_bare hit
  exact valid_bare (linked i o found)

private theorem reach_bare (path : Reach (bare h) i j) : Reach h i j := by
  induction path with
  | edge node link =>
    obtain ⟨_,found,rfl⟩ := from_bare node
    exact .edge found link
  | step node link _ ih =>
    obtain ⟨_,found,rfl⟩ := from_bare node
    exact .step found link ih

private theorem next_walk (found : h.node i = some o) (target : ObjectId)
    (ih : ∃ b, walk h target o.prototype fuel = some b) :
    ∃ b, walk h target (some i) (fuel+1) = some b := by
  by_cases same : i = target
  · exact ⟨true,by rw [walk,ite_eq_left same]⟩
  · obtain ⟨b,seen⟩ := ih
    exact ⟨b,by rw [walk,ite_eq_right same,found,Option.bind_some,seen]⟩

private theorem from_search {key : Key} {found : Option Found}
    (path : Search (bare h) i key fuel found) (target : ObjectId) :
    ∃ b, walk h target (some i) fuel = some b := by
  induction path with
  | own node entry =>
    obtain ⟨_,_,rfl⟩ := from_bare node
    cases entry
  | missing node _ stop =>
    obtain ⟨original,found,rfl⟩ := from_bare node
    change original.prototype = none at stop
    apply next_walk found
    exact ⟨false,by rw [stop,walk]⟩
  | parent node _ link _ ih =>
    obtain ⟨original,found,rfl⟩ := from_bare node
    change original.prototype = some _ at link
    apply next_walk found
    obtain ⟨b,seen⟩ := ih
    exact ⟨b,by rw [link,seen]⟩

theorem walk_total (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid proto)
    (enough : h.nodes.length ≤ fuel) (target : ObjectId) :
    ∃ b, walk h target proto fuel = some b := by
  cases proto with
  | none => exact ⟨false,by rw [walk]⟩
  | some i =>
    have bounded : (bare h).nodes.length ≤ fuel := by rw [bare,List.length_map]; exact enough
    obtain ⟨_,path⟩ := search_total (.string []) (linked_bare linked)
      (fun j loop => acyclic j (reach_bare loop)) (valid_bare valid) bounded
    exact from_search path target

end JsProof.Objects.Prototypes
