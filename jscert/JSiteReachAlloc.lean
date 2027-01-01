import JSiteReachWrite

/-! The allocator returns the new key (or chain) together with a state.
Only a successful pair equality exposes the second component. -/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {base : Watch} {a : Ty}
abbrev AllocationPair (a : Ty) := E (.pair a .t_state)
abbrev Environments := E (.seq .t_env_loc)

def Issued (base : Watch) (p : AllocationPair a) : Prop :=
  p.val.ok = true → Retains base (p.val.atN 1)

theorem paired (x : E a) (s : State) (h : Retains base s.val) :
    Issued base (F.sym42 x s) := by
  intro ok
  have ready := Site.inputs "," [x.val,s.val] ok
  change Retains base ((op {} "," [x.val,s.val]).atN 1)
  rw [Invariant.node_eq r42 ready]
  exact h

theorem unpack (x : E a) (s : State) (other : AllocationPair a)
    (eq : F.sym42 x s = other) (ok : (F.sym42 x s).val.ok = true) (p : Issued base other) :
    Retains base s.val := by
  rw [← eq] at p
  have ready := Site.inputs "," [x.val,s.val] ok
  have h := p ok
  change Retains base ((op {} "," [x.val,s.val]).atN 1) at h
  rw [Invariant.node_eq r42 ready] at h
  exact h

theorem optional (p : Prop) (a b : AllocationPair t) (x : Issued base a) (y : Issued base b) :
    Issued base (choose p a b) := by
  unfold choose
  split <;> assumption

theorem alloc (s : State) (obj : E .t_object) (p : Retains base s.val) :
    Issued base (F.object_alloc_2 s obj) := by
  intro ok
  have hs := Site.inputs "object_alloc" [s.val,obj.val] ok
  obtain ⟨o,e,i,eq,_,_⟩ := Stored.Frame.isLive (Stored.typed s.property) (Site.first hs)
  let l := loc (i.toNat + 65536)
  let v := pair l (store (s.val.replaceAt 2 (.z (i+1))) l obj.val)
  have call : compute {} "object_alloc" [s.val,obj.val] = some v := by
    unfold v
    rw [eq]
    rfl
  change Retains base ((op {} "object_alloc" [s.val,obj.val]).atN 1)
  rw [Invariant.compute_eq r323 hs call]
  unfold v
  rw [eq] at p ⊢
  exact ⟨p.toProjection.advance.store l obj.val (fun root hit => (p.fresh root hit).elim),
    fun root => (p.supply root).objectStep obj.val,fun root => (p.edits root).transport rfl⟩

theorem allocateEnvironment (s : State) (l record : T) (good : s.val.ok = true)
    (p : Retains base s.val) : Retains base ((allocEnv s.val l record).atN 1) := by
  obtain ⟨o,e,i,eq,_,_⟩ := Stored.Frame.isLive (Stored.typed s.property) good
  rw [eq] at p ⊢
  exact ⟨p.toProjection.advance.env (.z i) record,fun root => (p.supply root).envStep record,
    fun root => (p.edits root).change (l:=.z i) (v:=record) (p.good root).environments.1
      rfl (fun mem => (p.freshEnv root mem).elim)⟩

theorem declarative (s : State) (l : Environments) (p : Retains base s.val) :
    Issued base (F.lexical_env_alloc_decl_2 s l) := by
  intro ok
  have hs := Site.inputs "lexical_env_alloc_decl" [s.val,l.val] ok
  change Retains base ((op {} "lexical_env_alloc_decl" [s.val,l.val]).atN 1)
  rw [Invariant.compute_eq (v:=allocEnv s.val l.val (envDecl nilV)) r306 hs rfl]
  exact allocateEnvironment s _ _ (Site.first hs) p

theorem objectRecord (s : State) (l : Environments) (o : E .t_object_loc) (b : E .t_bool)
    (p : Retains base s.val) : Issued base (F.lexical_env_alloc_object_4 s l o b) := by
  intro ok
  have hs := Site.inputs "lexical_env_alloc_object" [s.val,l.val,o.val,b.val] ok
  change Retains base ((op {} "lexical_env_alloc_object" [s.val,l.val,o.val,b.val]).atN 1)
  rw [Invariant.compute_eq (v:=allocEnv s.val l.val (envObj o.val b.val)) r307 hs rfl]
  exact allocateEnvironment s _ _ (Site.first hs) p

end JsProof.JSCert.Typed.Reach
