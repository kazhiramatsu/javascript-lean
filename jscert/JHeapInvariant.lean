import JHeapReferences
import JHeapAllocation
import JHeapThrower
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false


/-- These locations are concrete indices in the preallocation table. -/
theorem global_location : pre "prealloc_global" = loc 21 := by rfl
theorem root_location : pre "prealloc_object_proto" = loc 61 := by rfl
theorem thrower_location : pre "prealloc_throw_type_error" = loc 73 := by rfl

theorem global_record : getKey (initial.atN 1) globalEnv = envObj (loc 21) no := by rfl

theorem env_lookup (k : T) :
    getKey (initial.atN 1) k = envObj (loc 21) no ↔ k = globalEnv := by
  constructor
  · intro h
    by_cases same : k = globalEnv
    · exact same
    have missing : ¬ Bound (initial.atN 1) k := fun hit => same ((env_domain k).mp hit)
    rw [getKey_missing missing] at h
    exact False.elim ((by decide : "None" ≠ "env_record_object") (congrArg T.tag h))
  · rintro rfl
    exact global_record

theorem env_missing (k : T) :
    getKey (initial.atN 1) k = absent ↔ k ≠ globalEnv := by
  constructor
  · rintro h rfl
    rw [global_record] at h
    exact (by decide : "env_record_object" ≠ "None") (congrArg T.tag h)
  · exact fun ne => getKey_missing (fun hit => ne ((env_domain k).mp hit)) _

/-- This predicate concerns the initial object environment. Declarative
    environments may be installed later by the shared allocator. -/
structure ObjectScope (s lex : T) : Prop where
  list : lex = ls lex.args
  unique : lex.args.Nodup
  references : ∀ k ∈ lex.args, ∃ i b,
    Bound (s.atN 1) k ∧ getKey (s.atN 1) k = envObj (loc i) (flag b) ∧
    IsObj (getObj s (loc i))

theorem global_scope : ObjectScope initial rootLex := by
  refine ⟨rfl,List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩,?_⟩
  intro k h
  have eq : k = globalEnv := List.mem_singleton.mp h
  subst k
  exact ⟨21,false,allocation_start.global,global_record,(lookup (by decide : 21 < capacity)).allocated.1⟩

private theorem Cell.scope_eq {owner k v} (h : Cell owner k v) (hk : k = "object_scope_") :
    v = present rootLex := by
  cases h <;> simp at hk ⊢

theorem scope_slot {i : Nat} (hi : i < capacity) :
    slot (getObj initial (loc i)) "object_scope_" = absent ∨
    slot (getObj initial (loc i)) "object_scope_" = present rootLex := by
  obtain ⟨a,u,m,eq,_,slots⟩ := lookup hi
  rw [eq]
  change getKey m (atom "object_scope_") absent = absent ∨
    getKey m (atom "object_scope_") absent = present rootLex
  rcases slots.lookup "object_scope_" absent with miss | live
  · exact .inl miss
  · exact .inr (live.scope_eq rfl)

theorem scope_closed {i : Nat} (hi : i < capacity) {lex : T}
    (hit : slot (getObj initial (loc i)) "object_scope_" = present lex) :
    lex = rootLex ∧ ObjectScope initial lex := by
  rcases scope_slot hi with missing | scope
  · rw [missing] at hit
    exact False.elim ((by decide : "None" ≠ "Some") (congrArg T.tag hit))
  · have eq : lex = rootLex := congrArg (fun t => t.atN 0) (hit.symm.trans scope)
    exact ⟨eq,eq.symm ▸ global_scope⟩

theorem thrower_live : LiveAccessor initial (some 73) :=
  ⟨(lookup (by decide : 73 < capacity)).allocated.1,_,initial_thrower_call⟩

/-- No accessor occurs as an initial own descriptor. The strict arguments
    descriptor can be constructed using a preallocated callable twice. -/
theorem strict_accessor_live :
    LiveDescriptor initial (.accessor (some 73) (some 73) false false) :=
  ⟨thrower_live,thrower_live⟩

/-- A finite certificate for the concrete initial state. This establishes
    reference closure and allocator freshness, without assumptions on
    termination of programs or on correctness of later writes. -/
structure InitialInvariant : Prop where
  clean : initial.ok = true
  names : preNames.length = capacity ∧ preNames.Nodup
  rows : initialObjects.length = capacity ∧ Contents initialObjects
  domain : ∀ k, IsObj (getObj initial k) ↔ ∃ i < capacity, k = loc i
  shape : ∀ i < capacity, Shape (loc i) (getObj initial (loc i))
  closure : Linked initial initial
  environment : ∀ k, Bound (initial.atN 1) k ↔ k = globalEnv
  global : getKey (initial.atN 1) globalEnv = envObj (loc 21) no
  lexical : ObjectScope initial rootLex
  slots : ∀ i < capacity, ∀ lex, slot (getObj initial (loc i)) "object_scope_" = present lex →
    lex = rootLex ∧ ObjectScope initial lex
  thrower : callSlot initial (loc 73) = present (.node "call_prealloc" [loc 73])
  allocator : Allocation initial 1

theorem initial_invariant : InitialInvariant :=
  ⟨initial_ok,⟨names_count,names_distinct⟩,⟨entries_count,initial_contents⟩,allocated_iff,
    fun _ h => lookup h,initial_linked,env_domain,global_record,global_scope,
    fun _ hi _ h => scope_closed hi h,initial_thrower_call,allocation_start⟩

end JsProof.JSCert.Typed.Total.Heap
