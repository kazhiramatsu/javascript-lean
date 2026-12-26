import ObjectAssignOrder
import ObjectKeys
import ObjectEffects

/-! Specialization to ordinary objects. Receiver identities are the
original source and target respectively. The search budget is recomputed
after each effect, so a getter may grow the heap or alter a prototype.
Primitive boxing is a separate realm operation. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign
variable {S : Type}

abbrev Boxing (S : Type) := Heap S → Value → Option (Outcome S ObjectId)

-- The default profile admits objects and nullish values. Supplying a
-- boxing policy also admits the chosen non-nullish primitives.
def noBox : Boxing S := fun _ _ => none

def ordinary (call : Calls S) (box : Boxing S := noBox) : Ops S where
  box := box
  keys := fun h i => (h.node i).map (fun o => (.normal o.ownKeys,h))
  own := fun h i k => (h.node i).map (fun o => (.normal (o.own k),h))
  read := fun h i k => get call h i k (.object i) h.nodes.length
  write := fun h i k v => set call h i k v (.object i) h.nodes.length

variable {call : Calls S} {box : Boxing S} {h h₁ h₂ : Heap S}
  {i j : ObjectId} {k : Key} {o : Object} {d : Descriptor} {v err : Value}

theorem ordinary_keys (node : h.node j = some o) (call : Calls S) (box : Boxing S) :
    (ordinary call box).keys h j = some (.normal o.ownKeys,h) := by
  simp only [ordinary,node,Option.map_some]

theorem ordinary_snapshot (node : h.node j = some o) (unique : o.Unique)
    (call : Calls S) (box : Boxing S) (i : ObjectId) :
    (copyObject i j).run (ordinary call box) h =
      ((each (copyKey i j) o.ownKeys).run (ordinary call box) h).map
        (Trace.prepend [.keys j (.normal o.ownKeys)]) ∧
    o.ownKeys.Nodup ∧ (∀ k, k ∈ o.ownKeys ↔ (o.own k).isSome = true) ∧
    o.ownKeys.Pairwise (fun a b => a.rank ≤ b.rank) ∧
    ∀ rank, o.ownKeys.filter (fun key => decide (key.rank = rank)) =
      o.creationOrder.filter (fun key => decide (key.rank = rank)) :=
  ⟨snapshot i (ordinary_keys node call box),o.ownKeys_unique unique,
    o.mem_ownKeys,o.ownKeys_sorted,o.ownKeys_stable⟩

theorem ordinary_own (node : h.node j = some o) (call : Calls S) (box : Boxing S) (k : Key) :
    (ordinary call box).own h j k = some (.normal (o.own k),h) := by
  simp only [ordinary,node,Option.map_some]

theorem ordinary_missing (node : h.node j = some o) (missing : o.own k = none)
    (call : Calls S) (box : Boxing S) (i : ObjectId) :
    (copyKey i j k).run (ordinary call box) h = some ⟨.normal (),h,[.own j k (.normal none)]⟩ := by
  have own := ordinary_own node call box k
  rw [missing] at own
  exact skip_key i own rfl

theorem ordinary_hidden (node : h.node j = some o) (present : o.own k = some d)
    (hidden : d.enumerable = false) (call : Calls S) (box : Boxing S) (i : ObjectId) :
    (copyKey i j k).run (ordinary call box) h =
      some ⟨.normal (),h,[.own j k (.normal (some d))]⟩ := by
  have own := ordinary_own node call box k
  rw [present] at own
  exact skip_key i own hidden

theorem ordinary_read_thrown (node : h.node j = some o) (present : o.own k = some d)
    (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.throwValue err,h₁))
    (box : Boxing S) (i : ObjectId) :
    (copyKey i j k).run (ordinary call box) h =
      some ⟨.throwValue err,h₁,[.own j k (.normal (some d)),.read j k (.throwValue err)]⟩ ∧
    ∃ g, call g (.object j) [] h = (.throwValue err,h₁) := by
  have own := ordinary_own node call box k
  rw [present] at own
  exact ⟨read_thrown i own visible (get_iff.mp read),read.throw_origin⟩

theorem ordinary_write {result : Completion Bool} (node : h.node j = some o)
    (present : o.own k = some d) (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.normal v,h₁))
    (write : Set call h₁ i k v (.object i) h₁.nodes.length (result,h₂)) (box : Boxing S) :
    (copyKey i j k).run (ordinary call box) h = some ⟨strict result,h₂,
      [.own j k (.normal (some d)),.read j k (.normal v),.write i k v result]⟩ := by
  have own := ordinary_own node call box k
  rw [present] at own
  exact key_write own visible (get_iff.mp read) (set_iff.mp write)

theorem ordinary_refused (node : h.node j = some o)
    (present : o.own k = some d) (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.normal v,h₁))
    (write : Set call h₁ i k v (.object i) h₁.nodes.length (.normal false,h₂)) (box : Boxing S) :
    h₂ = h₁ ∧ (copyKey i j k).run (ordinary call box) h = some ⟨.typeError,h₁,
      [.own j k (.normal (some d)),.read j k (.normal v),.write i k v (.normal false)]⟩ := by
  have prior := write.reject_preserves
  cases prior
  exact ⟨rfl,ordinary_write node present visible read write box⟩

theorem ordinary_write_thrown (node : h.node j = some o)
    (present : o.own k = some d) (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.normal v,h₁))
    (write : Set call h₁ i k v (.object i) h₁.nodes.length (.throwValue err,h₂)) (box : Boxing S) :
    (copyKey i j k).run (ordinary call box) h = some ⟨.throwValue err,h₂,
      [.own j k (.normal (some d)),.read j k (.normal v),.write i k v (.throwValue err)]⟩ ∧
    ∃ s, call s (.object i) [v] h₁ = (.throwValue err,h₂) :=
  ⟨ordinary_write node present visible read write box,write.throw_origin⟩

end JsProof.Objects.Assign
