import JHeapDomain
namespace JsProof.JSCert.Typed.Total.Heap
open Concrete Objects Values
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false


def frame (m e : T) (n : Nat) := T.node "state" [m,e,.z n]
def address (n : Nat) := loc (n + 65536)
def index (n : Nat) := T.z n
def Bound (m k : T) : Prop := k ∈ m.args.map first

theorem address_inj {i j : Nat} : address i = address j ↔ i = j := by
  simp only [address,loc_inj,Nat.add_right_cancel_iff]

theorem index_inj {i j : Nat} : index i = index j ↔ i = j := by
  simp only [index,T.z.injEq,Int.ofNat_inj]

theorem address_disjoint (i j : Nat) : address i ≠ index j := by
  intro h
  cases h

theorem address_not_initial {i : Nat} (hi : i < capacity) (n : Nat) : loc i ≠ address n := by
  intro eq
  have := loc_inj.mp eq
  unfold capacity at hi
  omega

theorem bound_put (m k x q : T) : Bound (putKey m k x) q ↔ q = k ∨ Bound m q := by
  change q ∈ first (pair k x) :: (removeKey m k).args.map first ↔ _
  rw [List.mem_cons]
  constructor
  · rintro (hit|tail)
    · exact .inl hit
    · obtain ⟨p,mem,eq⟩ := List.mem_map.mp tail
      exact .inr (List.mem_map.mpr ⟨p,((remove_member m k p).mp mem).1,eq⟩)
  · rintro (hit|tail)
    · exact .inl hit
    · by_cases h : q = k
      · exact .inl h
      · obtain ⟨p,mem,eq⟩ := List.mem_map.mp tail
        exact .inr (List.mem_map.mpr ⟨p,(remove_member m k p).mpr
          ⟨mem,fun e => h (eq.symm.trans e)⟩,eq⟩)

theorem mapped_put {m : T} (h : Mapped m) (k x : T) : Mapped (putKey m k x) := by
  intro p hp
  change p ∈ pair k x :: (removeKey m k).args at hp
  rcases List.mem_cons.mp hp with rfl | tail
  · exact Nat.lt_succ_self 1
  · exact h p ((remove_member m k p).mp tail).1

/-- The concrete allocator shares its counter between the two regions.
    Every tick after zero names either an object or an environment.
    Payload validity is separate from this representation invariant. -/
structure Allocation (s : T) (n : Nat) : Prop where
  layout : ∃ m e, s = frame m e n
  positive : 0 < n
  objects : UniqueKeys (s.atN 0) ∧ Mapped (s.atN 0)
  environments : UniqueKeys (s.atN 1) ∧ Mapped (s.atN 1)
  preallocated : ∀ i < capacity, Bound (s.atN 0) (loc i)
  global : Bound (s.atN 1) globalEnv
  objectKeys : ∀ k, Bound (s.atN 0) k →
    (∃ i < capacity, k = loc i) ∨ ∃ t, 0 < t ∧ t < n ∧ k = address t
  envKeys : ∀ k, Bound (s.atN 1) k → ∃ t < n, k = index t
  issued : ∀ t, 0 < t → t < n →
    (Bound (s.atN 0) (address t) ↔ ¬ Bound (s.atN 1) (index t))

variable {s : T} {n : Nat}

theorem Allocation.future_object (h : Allocation s n) {i : Nat} (hi : n ≤ i) :
    ¬ Bound (s.atN 0) (address i) := by
  intro hit
  rcases h.objectKeys _ hit with ⟨j,hj,eq⟩ | ⟨t,_,lt,eq⟩
  · exact address_not_initial hj i eq.symm
  · have := address_inj.mp eq
    omega

theorem Allocation.future_env (h : Allocation s n) {i : Nat} (hi : n ≤ i) :
    ¬ Bound (s.atN 1) (index i) := by
  intro hit
  obtain ⟨t,lt,eq⟩ := h.envKeys _ hit
  have := index_inj.mp eq
  omega

theorem Allocation.fresh (h : Allocation s n) :
    getObj s (address n) = .fault "dangling" ∧ getKey (s.atN 1) (index n) = absent :=
  ⟨getKey_missing (h.future_object (Nat.le_refl _)) _,getKey_missing (h.future_env (Nat.le_refl _)) _⟩

theorem Allocation.separate (h : Allocation s n) {k} (obj : Bound (s.atN 0) k) :
    ¬ Bound (s.atN 1) k := by
  intro env
  obtain ⟨t,_,rfl⟩ := h.envKeys _ env
  rcases h.objectKeys _ obj with ⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ <;> cases eq

theorem env_domain (k : T) : Bound (initial.atN 1) k ↔ k = globalEnv := by
  change k ∈ [globalEnv] ↔ _
  exact List.mem_singleton

theorem env_unique : UniqueKeys (initial.atN 1) := by
  change [globalEnv].Nodup
  exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩

theorem env_mapped : Mapped (initial.atN 1) := by
  intro p h
  change p ∈ [pair globalEnv (envObj (pre "prealloc_global") no)] at h
  have eq := List.mem_singleton.mp h
  rw [eq]
  exact Nat.lt_succ_self 1

theorem allocation_start : Allocation initial 1 := by
  refine ⟨⟨_,_,rfl⟩,by decide,⟨keys_distinct,heap_mapped⟩,⟨env_unique,env_mapped⟩,
    fun i hi => (key_domain _).mpr ⟨i,hi,rfl⟩,(env_domain _).mpr rfl,
    fun k h => .inl ((key_domain k).mp h),
    fun k h => ⟨0,by decide,(env_domain k).mp h⟩,?_⟩
  intro t pos small
  omega

def insertObject (s : T) (n : Nat) (x : T) :=
  store (s.replaceAt 2 (index (n+1))) (address n) x

def insertEnv (s : T) (n : Nat) (x : T) :=
  envWrite (s.replaceAt 2 (index (n+1))) (index n) x

theorem Allocation.object_step (h : Allocation s n) (x : T) :
    Allocation (insertObject s n x) (n+1) := by
  obtain ⟨m,e,rfl⟩ := h.layout
  change Allocation (frame (putKey m (address n) x) e (n+1)) _
  refine ⟨⟨_,_,rfl⟩,Nat.succ_pos _,⟨h.objects.1.put _ _,mapped_put h.objects.2 _ _⟩,
    h.environments,fun i hi => (bound_put _ _ _ _).mpr (.inr (h.preallocated i hi)),
    h.global,?_,?_,?_⟩
  · intro k hk
    rcases (bound_put m (address n) x k).mp hk with rfl | old
    · exact .inr ⟨n,h.positive,Nat.lt_succ_self _,rfl⟩
    · rcases h.objectKeys k old with pre | ⟨t,ht,lt,eq⟩
      · exact .inl pre
      · exact .inr ⟨t,ht,Nat.lt_succ_of_lt lt,eq⟩
  · intro k hk
    obtain ⟨t,lt,eq⟩ := h.envKeys k hk
    exact ⟨t,Nat.lt_succ_of_lt lt,eq⟩
  · intro t pos lt
    change Bound (putKey m (address n) x) (address t) ↔ ¬ Bound e (index t)
    rw [bound_put,address_inj]
    by_cases eq : t = n
    · subst t
      exact ⟨fun _ => h.future_env (Nat.le_refl _),fun _ => .inl rfl⟩
    · rw [or_iff_right eq]
      exact h.issued t pos (by omega)

theorem Allocation.env_step (h : Allocation s n) (x : T) :
    Allocation (insertEnv s n x) (n+1) := by
  obtain ⟨m,e,rfl⟩ := h.layout
  change Allocation (frame m (putKey e (index n) x) (n+1)) _
  refine ⟨⟨_,_,rfl⟩,Nat.succ_pos _,h.objects,
    ⟨h.environments.1.put _ _,mapped_put h.environments.2 _ _⟩,
    h.preallocated,(bound_put _ _ _ _).mpr (.inr h.global),?_,?_,?_⟩
  · intro k hk
    rcases h.objectKeys k hk with pre | ⟨t,ht,lt,eq⟩
    · exact .inl pre
    · exact .inr ⟨t,ht,Nat.lt_succ_of_lt lt,eq⟩
  · intro k hk
    rcases (bound_put e (index n) x k).mp hk with rfl | old
    · exact ⟨n,Nat.lt_succ_self _,rfl⟩
    · obtain ⟨t,lt,eq⟩ := h.envKeys k old
      exact ⟨t,Nat.lt_succ_of_lt lt,eq⟩
  · intro t pos lt
    change Bound m (address t) ↔ ¬ Bound (putKey e (index n) x) (index t)
    rw [bound_put,index_inj]
    by_cases eq : t = n
    · subst t
      exact ⟨fun a => (h.future_object (Nat.le_refl _) a).elim,
        fun b => (b (.inl rfl)).elim⟩
    · rw [or_iff_right eq]
      exact h.issued t pos (by omega)

theorem Allocation.counter (h : Allocation s n) : s.atN 2 = index n := by
  obtain ⟨m,e,rfl⟩ := h.layout
  rfl

theorem Allocation.object_alloc (h : Allocation s n) (x : T) :
    heapOps "object_alloc" [s,x] = some (pair (address n) (insertObject s n x)) ∧
    Allocation (insertObject s n x) (n+1) ∧
    getObj (insertObject s n x) (address n) = x ∧
    (∀ k, k ≠ address n → getObj (insertObject s n x) k = getObj s k) ∧
    (insertObject s n x).atN 1 = s.atN 1 := by
  obtain ⟨m,e,rfl⟩ := h.layout
  exact ⟨rfl,h.object_step x,getKey_put m _ _ _,
    fun _ ne => getKey_other h.objects.1 ne _ _,rfl⟩

theorem Allocation.env_alloc (h : Allocation s n) (lex x : T) :
    allocEnv s lex x = pair (ls (index n :: lex.args)) (insertEnv s n x) ∧
    Allocation (insertEnv s n x) (n+1) ∧
    getKey ((insertEnv s n x).atN 1) (index n) = x ∧
    (∀ k, k ≠ index n → getKey ((insertEnv s n x).atN 1) k = getKey (s.atN 1) k) ∧
    (insertEnv s n x).atN 0 = s.atN 0 := by
  obtain ⟨m,e,rfl⟩ := h.layout
  exact ⟨rfl,h.env_step x,getKey_put e _ _ _,
    fun _ ne => getKey_other h.environments.1 ne _ _,rfl⟩

theorem initial_fresh :
    getObj initial (loc 65537) = .fault "dangling" ∧
    getKey (initial.atN 1) (.z 1) = absent := allocation_start.fresh

end JsProof.JSCert.Typed.Total.Heap
