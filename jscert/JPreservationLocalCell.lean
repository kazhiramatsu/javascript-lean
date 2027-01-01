import JPreservationLocalStore

/-!
A declarative record can grow or have a binding changed in place. The
same specification applies after any number of intervening allocations.
The key, mutability and stored value have concrete representation proofs.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

structure Record (s l d : T) : Prop where
  state : StateOK s
  hit : getKey (s.atN 1) l = envDecl d

theorem Record.live (h : Record s l d) : Bound (s.atN 1) l := by
  apply Classical.byContradiction
  intro miss
  have clash := (getKey_missing miss absent).symm.trans h.hit
  exact (by decide : ("None" : String) ≠ "env_record_decl") (T.node.inj clash).1

theorem Record.local_key (h : Record s l d) : globalEnv ≠ l := by
  intro eq
  have hit := h.hit
  rw [← eq,h.state.global] at hit
  exact (by decide : ("env_record_object" : String) ≠ "env_record_decl") (T.node.inj hit).1

theorem Record.bindings (h : Record s l d) : Bindings s d := by
  have r := h.state.records l h.live
  have eq := h.hit
  generalize getKey (s.atN 1) l = entry at eq r
  cases r with
  | object _ _ => exact False.elim ((by decide : ("env_record_object" : String) ≠
      "env_record_decl") (T.node.inj eq).1)
  | declarative b =>
    obtain rfl := singleton (T.node.inj eq).2
    exact b

theorem Record.typed (h : Record s l d) (hs : Has .t_state s) :
    Has .t_env_loc l ∧ Has .t_decl_env_record d := by
  obtain ⟨i,rfl⟩ := h.state.env_index h.live
  have hit : getKey (s.atN 1) (index i) ≠ absent := by
    rw [h.hit]
    intro eq
    exact (by decide : ("env_record_decl" : String) ≠ "None") (T.node.inj eq).1
  have env : Has .t_env_record (getKey (s.atN 1) (index i)) := Has.readEnv hs (.envId i) hit
  rw [h.hit] at env
  exact ⟨.envId i,.declPart env⟩

theorem Record.later (h : Record s l d) (next : StateOK t) (frame : Extends s t) :
    Record t l d := ⟨next,(frame.environments _ h.live).2.trans h.hit⟩

def set (s l d k m v : T) := envWrite s l (envDecl (putKey d k (pair m v)))

theorem Record.edited (h : Record s l d) (k m v : T) :
    Edited s (set s l d k m v) l (envDecl (putKey d k (pair m v))) := by
  obtain ⟨_,a⟩ := h.state.allocation
  exact editing a h.live _

theorem Record.write (h : Record s l d) (key : Name k) (mu : Mutable m) (value : Value s v) :
    Record (set s l d k m v) l (putKey d k (pair m v)) := by
  refine ⟨replace_record h.state h.live h.local_key (.declarative ?_),
    (h.edited k m v).written⟩
  refine ⟨rfl,h.bindings.unique.put _ _,?_⟩
  intro p hp
  change p ∈ pair k (pair m v) :: (removeKey d k).args at hp
  rcases List.mem_cons.mp hp with same | earlier
  · exact ⟨_,_,_,same,key,mu,value⟩
  · exact h.bindings.cells p ((remove_member _ _ p).mp earlier).1

theorem Record.write_eq (h : Record s l d) (key : Name k) (mu : Mutable m) (value : Value s v) :
    op {} "env_record_write_decl_env" [s,l,k,m,v] = set s l d k m v := by
  apply compute_eq r183 (Catch.five_ok h.state.clean (h.state.env_clean h.live)
    key.clean (mu.valid (s := s)).1 value.clean)
  change some (if (getKey (s.atN 1) l).tag == "env_record_decl" then
    envWrite s l (envDecl (putKey ((getKey (s.atN 1) l).atN 0) k (pair m v))) else s) = _
  rw [h.hit]
  rfl

theorem Record.write_typed (h : Record s l d) (hs : Has .t_state s)
    (key : Name k) (typed : Has .t_mutability m) (mu : Mutable m) (value : Value s v) :
    Has .t_state (set s l d k m v) :=
  has_op (.group3 .env_record_write_decl_env_5)
    (.cons hs (.cons (h.typed hs).1 (.cons key.typed (.cons typed (.cons value.typed .nil)))))
    (h.write_eq key mu value)

theorem Record.lookup (h : Record s l d) (hit : getKey d k = pair m v) :
    Name k ∧ Mutable m ∧ Value s v := by
  have bound : Bound d k := by
    apply Classical.byContradiction
    intro miss
    rw [getKey_missing miss] at hit
    exact (by decide : ("None" : String) ≠ ",") (T.node.inj hit).1
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp bound
  obtain ⟨k',m',v',rfl,name,mu,value⟩ := h.bindings.cells _ mem
  change k' = k at eq
  subst k'
  have same : pair m' v' = pair m v :=
    (getKey_member h.bindings.unique mem absent).symm.trans hit
  obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj same).2
  exact ⟨name,mu,value⟩

theorem Record.elsewhere (h : Record s l d) (ne : x ≠ k) (m v : T) :
    getKey ((getKey ((set s l d k m v).atN 1) l).atN 0) x = getKey d x := by
  rw [(h.edited k m v).written]
  exact getKey_other h.bindings.unique ne (pair m v) _

end JsProof.JSCert.Typed.Invariant.Local
