import FlowContract
import ObjectPrototypeAllocation

/-!
Heap witnesses for contracts. A fresh module and any extension by a
well-formed ordinary record have live identities and finite prototype
paths. Accessor identities have to be callable declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)

def RecordOK (m : Module) (h : Heap) (o : Object) : Prop :=
  h.Valid o.prototype ∧
  (∀ i, o.prototype = some i → Module.functionAt m i = none) ∧
  o.Unique ∧ ∀ k d, (k,d) ∈ o.properties → k.Valid ∧ validDescriptor m h d

variable {m : Module} {h : Heap} {id : Nat} {o : Object}

theorem heap_member (node : h.node id = some o) : o ∈ h.nodes := by
  suffices ∀ ns i, (⟨ns,()⟩ : Heap).node i = some o → o ∈ ns from this _ _ node
  intro ns
  induction ns with
  | nil => intro i bad; cases i <;> cases bad
  | cons a ns ih =>
    intro i eq
    cases i with
    | zero => cases Option.some.inj eq; exact .head _
    | succ i => exact .tail _ (ih i eq)

theorem Module.initial_member (mem : o ∈ (Module.initial m).heap.nodes) :
    o = {} ∨ o = { prototype := some 0 } := by
  cases mem with
  | head => exact .inl rfl
  | tail _ tail =>
    right
    induction m with
    | nil => cases tail
    | cons _ _ ih =>
      cases tail with
      | head => rfl
      | tail _ rest => exact ih rest

theorem Module.root_valid (m : Module) : (Module.initial m).heap.Valid (some 0) :=
  ⟨_,rfl⟩

theorem Extension.initial (m : Module) : Extension m (Module.initial m).heap := by
  refine ⟨⟨[],(List.append_nil _).symm⟩,?_,?_,?_,?_,?_⟩
  · intro i a node
    rcases Module.initial_member (m := m) (heap_member node) with rfl | rfl
    · trivial
    · exact Module.root_valid m
  · apply Objects.Heap.acyclic_of_rank (fun i => i)
    intro i j a node edge
    cases i with
    | zero => cases Option.some.inj node; cases edge
    | succ i =>
      rcases Module.initial_member (m := m) (heap_member node) with rfl | rfl
      · cases edge
      · cases edge; exact Nat.succ_pos _
  · intro a mem i eq
    rcases Module.initial_member (m := m) mem with rfl | rfl
    · cases eq
    · cases eq; rfl
  · intro a mem
    rcases Module.initial_member (m := m) mem with rfl | rfl <;> exact List.nodup_nil
  · intro a mem k d pair
    rcases Module.initial_member (m := m) mem with rfl | rfl <;> cases pair

theorem validValue.allocate {v : Val} (ok : validValue h v) (o : Object) :
    validValue (h.allocate o).2 v := by
  cases v with
  | object i => exact Objects.Heap.Valid.after (h := h) (parent := some i) ok o
  | _ => exact ok

theorem validDescriptor.allocate {d : Descriptor} (ok : validDescriptor m h d) (o : Object) :
    validDescriptor m (h.allocate o).2 d := by
  cases d with
  | data v _ _ _ => exact validValue.allocate (h := h) (v := v) ok o
  | accessor _ _ _ _ => exact ok

theorem Extension.allocate (before : Extension m h) (ok : RecordOK m h o) :
    Extension m (h.allocate o).2 := by
  obtain ⟨parent,proto,unique,fields⟩ := ok
  refine ⟨?_,before.linked.allocate parent,before.acyclic.allocate before.linked parent,?_,?_,?_⟩
  · obtain ⟨extra,eq⟩ := before.registry
    refine ⟨extra ++ [o],?_⟩
    change h.nodes ++ [o] = _
    rw [eq,List.append_assoc]
  · intro a mem
    rcases List.mem_append.mp mem with old | new
    · exact before.prototypes a old
    · cases List.mem_singleton.mp new; exact proto
  · intro a mem
    rcases List.mem_append.mp mem with old | new
    · exact before.unique a old
    · cases List.mem_singleton.mp new; exact unique
  · intro a mem k d pair
    have valid : k.Valid ∧ validDescriptor m h d := by
      rcases List.mem_append.mp mem with old | new
      · exact before.properties a old k d pair
      · cases List.mem_singleton.mp new; exact fields k d pair
    exact ⟨valid.1,validDescriptor.allocate valid.2 o⟩

theorem Extension.fresh (before : Extension m h) (o : Object) :
    Module.functionAt m (h.allocate o).1 = none := by
  have bound : m.length < h.nodes.length := by
    obtain ⟨extra,eq⟩ := before.registry
    rw [eq,List.length_append,Module.initial,List.length_cons,List.length_map]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  suffices ∀ i, m.length < i → Module.functionAt m i = none from this _ bound
  intro i lt
  cases i with
  | zero => rfl
  | succ j =>
    suffices ∀ (xs : Module) k, xs.length ≤ k → Module.entryAt xs k = none from
      this m j (Nat.le_of_lt_succ lt)
    intro xs
    induction xs with
    | nil => intro k _; rfl
    | cons _ _ ih =>
      intro k le
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ le)
      | succ k => exact ih k (Nat.le_of_succ_le_succ le)

theorem admissible.extension {r args} (ok : admissible m h r args) : Extension m h := by
  rcases ok.1 with rfl | ext
  · exact Extension.initial m
  · exact ext

end JsProof.Flow
