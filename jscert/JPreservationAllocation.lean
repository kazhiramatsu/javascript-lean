import JPreservationTransfer

/-!
Fresh allocation in the concrete store. Payloads are checked against
the pre-state. Both old regions, all saved values and the root environment
are preserved, and the result contains a live new cell.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

variable {s t k m v lex x : T} {n : Nat}

theorem object_frame (a : Allocation s n) (x : T) : Extends s (insertObject s n x) := by
  obtain ⟨m,e,rfl⟩ := a.layout
  constructor
  · intro k hk
    have ne : k ≠ address n := fun eq => a.future_object (Nat.le_refl _) (eq ▸ hk)
    exact ⟨(bound_put m (address n) x k).mpr (.inr hk),getKey_other a.objects.1 ne _ _⟩
  · exact fun _ h => ⟨h,rfl⟩

theorem env_frame (a : Allocation s n) (x : T) : Extends s (insertEnv s n x) := by
  obtain ⟨m,e,rfl⟩ := a.layout
  constructor
  · exact fun _ h => ⟨h,rfl⟩
  · intro k hk
    have ne : k ≠ index n := fun eq => a.future_env (Nat.le_refl _) (eq ▸ hk)
    exact ⟨(bound_put e (index n) x k).mpr (.inr hk),getKey_other a.environments.1 ne _ _⟩

private theorem at_put {p} (mem : p ∈ m.args) (live : Linked s m) : Linked s p := by
  cases m with
  | node tag xs =>
    rw [Linked] at live
    change p ∈ xs at mem
    clear tag
    induction xs with
    | nil => cases mem
    | cons q xs ih =>
      rw [LinkedAll] at live
      rcases List.mem_cons.mp mem with rfl | tail
      · exact live.1
      · exact ih live.2 tail
  | _ => cases mem

theorem linked_put (hm : Linked s m) (hk : Linked s k) (hv : Linked s v) :
    Linked s (putKey m k v) := by
  rw [putKey,ls,Linked,LinkedAll]
  refine ⟨?_,LinkedAll.of_mem ?_⟩
  · simp only [pair,Linked,LinkedAll,hk,hv,and_true]
  · intro p mem
    exact at_put ((remove_member m k p).mp mem).1 hm

private theorem frame_live {e} : Linked t (frame m e n) ↔ Linked t m ∧ Linked t e := by
  simp only [frame,Linked,LinkedAll,and_true]

theorem Value.linked (h : Value s v) : Linked s v := by
  cases h with
  | primitive p => cases p <;> simp [Concrete.undef,Objects.Value.undef,nullV,flag,num,units,Linked,LiveValue]
  | object live =>
    rw [loc,Linked,LiveValue]
    exact live

theorem Mutable.valid (h : Mutable k) : k.ok = true ∧ Linked s k := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [atom,T.ok,Linked,LinkedAll]

theorem Bindings.valid (h : Bindings s m) : m.ok = true ∧ Linked s m := by
  have cells : ∀ p ∈ m.args, p.ok = true ∧ Linked s p := by
    intro p mem
    obtain ⟨k,a,x,rfl,⟨u,rfl,_⟩,kind,value⟩ := h.cells p mem
    obtain ⟨ok,link⟩ := kind.valid (s := s)
    simp [pair,units,T.ok,ok,value.clean,Linked,LinkedAll,LiveValue,link,value.linked]
  rw [h.list,ls,Linked]
  simp only [T.ok,List.all_eq_true]
  exact ⟨fun p mem => (cells p mem).1,LinkedAll.of_mem (fun p mem => (cells p mem).2)⟩

theorem Environment.valid (h : Environment s x) : x.ok = true ∧ Linked s x := by
  cases h with
  | object b live =>
    simp [envObj,flag,T.ok,loc,Linked,LinkedAll,LiveValue]
    exact live
  | declarative bindings =>
    simp [envDecl,T.ok,Linked,LinkedAll,bindings.valid.1,bindings.valid.2]

theorem empty_record (s : T) : Environment s (envDecl nilV) :=
  .declarative ⟨rfl,List.nodup_nil,by intro _ h; cases h⟩

theorem StateOK.insert_environment (h : StateOK s) (a : Allocation s n)
    (env : Environment s x) : StateOK (insertEnv s n x) := by
  obtain ⟨m,e,rfl⟩ := a.layout
  have keep := env_frame a x
  have later := keep.later h
  have made := a.env_step x
  refine ⟨?_,⟨n+1,made⟩,?_,(keep.environments _ a.global).2.trans h.global,?_,?_⟩
  · apply envWriteOK (setOK 2 h.clean (by simp [index,T.ok])) (by simp [index,T.ok]) env.valid.1
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  · obtain ⟨objects,environments⟩ := frame_live.mp (later.linked _ h.linked)
    exact (frame_live (m := m) (e := putKey e (index n) x) (n := n+1)).mpr
      ⟨objects,linked_put environments (by simp [index,Linked]) (later.linked _ env.valid.2)⟩
  · exact fun k hk => keep.objectAt h (h.objects k hk)
  · intro k hk
    rcases (bound_put e (index n) x k).mp hk with rfl | old
    · rw [(a.env_alloc nilV x).2.2.1]
      exact env.later later
    · rw [(keep.environments k old).2]
      exact (h.records k old).later later

theorem Chain.push (h : Chain s lex) (a : Allocation s n) (x : T) :
    Chain (insertEnv s n x) (ls (index n :: lex.args)) := by
  have out : index n ∉ lex.args := fun mem => a.future_env (Nat.le_refl _) (h.live _ mem)
  refine ⟨rfl,List.nodup_cons.mpr ⟨out,h.unique⟩,?_,?_⟩
  · change (index n :: lex.args).getLast? = some globalEnv
    have last := h.last
    cases eq : lex.args with
    | nil => rw [eq] at last; cases last
    | cons z zs => rw [eq] at last; exact last
  · intro k hk
    obtain ⟨m,e,rfl⟩ := a.layout
    rcases List.mem_cons.mp hk with rfl | old
    · exact (bound_put e (index n) x _).mpr (.inl rfl)
    · exact (bound_put e (index n) x _).mpr (.inr (h.live _ old))

theorem StateOK.alloc_environment (h : StateOK s) (a : Allocation s n) (chain : Chain s lex)
    (env : Environment s x) :
    ∃ l t, allocEnv s lex x = pair l t ∧ StateOK t ∧ Chain t l ∧ Extends s t ∧
      l.args = index n :: lex.args ∧ getKey (t.atN 1) (index n) = x := by
  obtain ⟨step,_,read,_⟩ := a.env_alloc lex x
  exact ⟨_,_,step,h.insert_environment a env,chain.push a x,env_frame a x,rfl,read⟩

/-- A body may refer to existing objects and callables. This constructor
    does not require a post-state invariant as a premise. -/
structure Fresh (s x : T) : Prop where
  live : IsObj x
  closed : Linked s x
  keys : UniqueKeys (x.atN 2)
  slots : Mapped (x.atN 2)
  label : ∃ u, x.atN 1 = units u
  parent : slot x "object_proto_" = nullV ∨ ∃ i, slot x "object_proto_" = loc i ∧ Ends s (loc i)
  scope : slot x "object_scope_" = absent ∨
    ∃ l, slot x "object_scope_" = present l ∧ Chain s l

theorem Fresh.ordinary (h : StateOK s) (proto : v = nullV ∨ ∃ i, v = loc i ∧ IsObj (getObj s (loc i)))
    (u : Text) : Fresh s (newObject v (units u)) := by
  refine ⟨newOK v (by simp [units,T.ok]),?_,List.nodup_nil,(by intro _ mem; cases mem),
    ⟨u,rfl⟩,?_,.inl rfl⟩
  · have raw (p : Option Nat) (ok : ∀ i, p = some i → IsObj (getObj s (loc i))) :
        Linked s (record {prototype := p} (units u) nilV) := by
      have body : LiveObject s {prototype := p} :=
        ⟨List.nodup_nil,ok,by intro _ _ impossible; cases impossible⟩
      simp [record,units,nilV,atom,Linked,LinkedAll,LiveValue,body]
    rcases proto with rfl | ⟨i,rfl,yes⟩
    · exact raw none (by intro _ impossible; cases impossible)
    · exact raw (some i) (fun _ eq => Option.some.inj eq ▸ yes)
  · rcases proto with rfl | ⟨i,rfl,yes⟩
    · exact .inl rfl
    · exact .inr ⟨i,rfl,(h.objects _ ((h.domain _).mp yes)).chain⟩

theorem StateOK.insert_object (h : StateOK s) (a : Allocation s n) (body : Fresh s x) :
    StateOK (insertObject s n x) := by
  obtain ⟨m,e,rfl⟩ := a.layout
  have keep := object_frame a x
  have later := keep.later h
  have made := a.object_step x
  have read := (a.object_alloc x).2.2.1
  refine ⟨?_,⟨n+1,made⟩,?_,h.global,?_,?_⟩
  · apply storeOK (setOK 2 h.clean (by simp [index,T.ok])) (by simp [address,loc,T.ok]) body.live.clean
    exact Nat.succ_pos _
  · obtain ⟨objects,environments⟩ := frame_live.mp (later.linked _ h.linked)
    have key : Linked (insertObject (frame m e n) n x) (address n) := by
      rw [address,loc,Linked,LiveValue]
      exact read.symm ▸ body.live
    exact (frame_live (m := putKey m (address n) x) (e := e) (n := n+1)).mpr
      ⟨linked_put objects key (later.linked _ body.closed),environments⟩
  · intro k hk
    rcases (bound_put m (address n) x k).mp hk with rfl | old
    · refine ⟨by rw [read]; exact body.live,by rw [read]; exact body.keys,
        by rw [read]; exact body.slots,by rw [read]; exact body.label,?_,?_⟩
      · rcases body.parent with root | ⟨i,parent,ends⟩
        · exact .root (by rw [read]; exact root)
        · exact .next (by rw [read]; exact parent) (keep.ends ends)
      · rw [read]
        exact body.scope.imp_right fun ⟨l,eq,h⟩ => ⟨l,eq,h.later later⟩
    · exact keep.objectAt h (h.objects k old)
  · exact fun k hk => (h.records k hk).later later

theorem StateOK.alloc_object (h : StateOK s) (a : Allocation s n) (body : Fresh s x) :
    ∃ t, heapOps "object_alloc" [s,x] = some (pair (address n) t) ∧ StateOK t ∧
      Extends s t ∧ getObj t (address n) = x ∧ Value t (address n) := by
  obtain ⟨step,_,read,_⟩ := a.object_alloc x
  exact ⟨_,step,h.insert_object a body,object_frame a x,read,.object (read.symm ▸ body.live)⟩

end JsProof.JSCert.Typed.Invariant
