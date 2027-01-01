import FlowRegistry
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
  (∀ i, o.prototype = some i → Module.callableAt m i = none) ∧
  o.Unique ∧ ∀ k d, (k,d) ∈ o.properties → k.Valid ∧ validDescriptor m h d

variable {m : Module} {h : Heap} {id : Nat} {o : Object}

theorem heap_member (node : h.node id = some o) : o ∈ h.nodes := by
  suffices ∀ ns i, (⟨ns,h.extra⟩ : Heap).node i = some o → o ∈ ns from this _ _ node
  intro ns
  induction ns with
  | nil => intro i bad; cases i <;> cases bad
  | cons a ns ih =>
    intro i eq
    cases i with
    | zero => cases Option.some.inj eq; exact .head _
    | succ i => exact .tail _ (ih i eq)

theorem Module.root_valid (m : Module) : (Module.initial m).heap.Valid (some 0) :=
  ⟨_,rfl⟩

theorem Extension.initial (m : Module) : Extension m (Module.initial m).heap := by
  refine ⟨⟨[],(List.append_nil _).symm⟩,?_,?_,?_,?_,?_,.head _,?_,rfl,rfl,rfl⟩
  · intro i a node
    rcases Module.initial_member (m := m) (heap_member node) with rfl | rfl | rfl
    · trivial
    · exact Module.root_valid m
    · exact Module.root_valid m
  · apply Objects.Heap.acyclic_of_rank (fun i => i)
    intro i j a node edge
    cases i with
    | zero => cases Option.some.inj node; cases edge
    | succ i =>
      rcases Module.initial_member (m := m) (heap_member node) with rfl | rfl | rfl
      · cases edge
      · cases edge; exact Nat.succ_pos _
      · cases edge; exact Nat.succ_pos _
  · intro a mem i eq
    rcases Module.initial_member (m := m) mem with rfl | rfl | rfl
    · cases eq
    · cases eq; rfl
    · cases eq; rfl
  · intro a mem
    rcases Module.initial_member (m := m) mem with rfl | rfl | rfl
    · exact List.nodup_nil
    · exact List.nodup_nil
    · exact Module.prototype_unique m
  · intro a mem k d pair
    rcases Module.initial_member (m := m) mem with rfl | rfl | rfl
    · cases pair
    · cases pair
    · exact Module.prototype_fields m k d pair
  · intro i mem
    cases List.mem_singleton.mp mem
    exact ⟨Nat.succ_ne_zero _,Module.past_builtins (Nat.le_refl _),_,0,true,
      Module.initial_array m,rfl,by decide,Module.prototype_fits m⟩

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
  refine ⟨?_,before.linked.allocate parent,before.acyclic.allocate before.linked parent,?_,?_,?_,
    before.prototypeArray,?_,before.lexical⟩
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

  · intro i mem
    obtain ⟨nonzero,normal,a,n,w,node,len,small,fits⟩ := before.tagged i mem
    exact ⟨nonzero,normal,a,n,w,Objects.Heap.allocate_preserves node _,len,small,fits⟩

theorem Extension.after_intrinsics (before : Extension m h) :
    Module.arrayProto m < h.nodes.length := by
  obtain ⟨extra,eq⟩ := before.registry
  rw [eq,List.length_append,Module.initial_length]
  exact Nat.le_add_right _ _

theorem Extension.fresh (before : Extension m h) (o : Object) :
    Module.callableAt m (h.allocate o).1 = none :=
  Module.past_builtins (Nat.le_of_lt before.after_intrinsics)

theorem Extension.registryOnly (before : Extension m h) (i : Nat) :
    Module.callableIn m h i = Module.callableAt m i := by
  rw [Module.callableIn]
  cases Module.callableAt m i with
  | some => rfl
  | none => rw [closureAt,before.lexical.1,boundAt,before.lexical.2.2]; rfl

theorem Extension.freshObject (before : Extension m h) (o : Object) :
    Module.callableIn m (h.allocate o).2 (h.allocate o).1 = none := by
  change Module.callableIn m h _ = _
  rw [before.registryOnly]
  exact before.fresh o

theorem isArray.member {i : Nat} (has : isArray h i = true) :
    i ∈ h.extra.arrays := by
  suffices ∀ xs : List Nat, xs.contains i = true → i ∈ xs from this _ has
  intro xs
  induction xs with
  | nil => intro no; cases no
  | cons a xs ih =>
    intro ok
    rw [List.contains_cons] at ok
    rcases (Bool.or_eq_true _ _).mp ok with eq | mem
    · cases Nat.eq_of_beq_eq_true eq; exact .head _
    · exact .tail _ (ih mem)

theorem Extension.untagged (before : Extension m h) :
    isArray h h.nodes.length = false := by
  apply Bool.eq_false_iff.mpr
  intro has
  obtain ⟨_,_,_,_,_,node,_⟩ := before.tagged _ (isArray.member has)
  exact Nat.lt_irrefl _ (Objects.Heap.node_lt node)

theorem admissible.extension {r args} (ok : admissible m h r args) : Extension m h := by
  rcases ok.1 with rfl | ext
  · exact Extension.initial m
  · exact ext

end JsProof.Flow
