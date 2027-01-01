import JPreservationBindOps

/-!
Updating an existing declarative environment. Objects and allocation
identities stay fixed. This is weaker than Extends, which would require
all previous environment records to survive verbatim.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

structure Edited (s t l x : T) : Prop where
  objects : t.atN 0 = s.atN 0
  environments : t.atN 1 = putKey (s.atN 1) l x
  clock : t.atN 2 = s.atN 2
  live : Bound (s.atN 1) l

theorem Edited.bound (h : Edited s t l x) (q : T) :
    Bound (t.atN 1) q ↔ Bound (s.atN 1) q := by
  rw [h.environments,bound_put]
  exact ⟨fun u => u.elim (fun e => e.symm ▸ h.live) id,.inr⟩

theorem Edited.written (h : Edited s t l x) : getKey (t.atN 1) l = x := by
  rw [h.environments,getKey_put]

theorem Edited.other (h : Edited s t l x) (a : Allocation s n) (nq : k ≠ l) :
    getKey (t.atN 1) k = getKey (s.atN 1) k := by
  rw [h.environments,getKey_other a.environments.1 nq]

theorem Edited.read (h : Edited s t l x) (q : T) : getObj t q = getObj s q := by
  rw [getObj,h.objects]; rfl

theorem Edited.later (h : Edited s t l x) : Later s t :=
  ⟨fun i p => by rw [h.read]; exact p,fun q => (h.bound q).mpr,fun i p => by
    simp only [LiveAccessor,callSlot,h.read] at *
    exact p⟩

theorem Edited.ends (h : Edited s t l x) (r : Ends s k) : Ends t k := by
  induction r with
  | root edge => exact .root (by rw [h.read]; exact edge)
  | next edge _ ih => exact .next (by rw [h.read]; exact edge) ih

theorem Edited.objectAt (h : Edited s t l x) (o : ObjectAt s k) : ObjectAt t k := by
  refine ⟨by rw [h.read]; exact o.live,by rw [h.read]; exact o.keys,
    by rw [h.read]; exact o.slots,by rw [h.read]; exact o.label,h.ends o.chain,?_⟩
  rw [h.read]
  exact o.scope.imp_right fun ⟨lex,link,ok⟩ => ⟨lex,link,ok.later h.later⟩

theorem editing (a : Allocation s n) (bound : Bound (s.atN 1) l) (x : T) :
    Edited s (envWrite s l x) l x := by
  obtain ⟨_,_,rfl⟩ := a.layout
  exact ⟨rfl,rfl,rfl,bound⟩

theorem allocation (a : Allocation s n) (bound : Bound (s.atN 1) l) (x : T) :
    Allocation (envWrite s l x) n := by
  have edit := editing a bound x
  obtain ⟨m,e,rfl⟩ := a.layout
  refine ⟨⟨m,putKey e l x,rfl⟩,a.positive,a.objects,
    ⟨a.environments.1.put _ _,mapped_put a.environments.2 _ _⟩,a.preallocated,
    (edit.bound _).mpr a.global,a.objectKeys,fun k hk => a.envKeys k ((edit.bound k).mp hk),?_⟩
  intro i pos lt
  rw [edit.bound]
  exact a.issued i pos lt

theorem replace_record (hs : StateOK s) (live : Bound (s.atN 1) l) (away : globalEnv ≠ l)
    (record : Environment s x) : StateOK (envWrite s l x) := by
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨m,e,rfl⟩ := a.layout
  have edit := editing a live x
  refine ⟨envWriteOK hs.clean (hs.env_clean live) record.valid.1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)),
    ⟨n,allocation a live x⟩,?_,(edit.other a away).trans hs.global,
    fun k hk => edit.objectAt (hs.objects k hk),?_⟩
  · have link := edit.later.linked _ hs.linked
    change Linked _ (frame m (putKey e l x) n)
    simp only [frame,Linked,LinkedAll,and_true] at link ⊢
    have key : Linked (envWrite (frame m e n) l x) l := by
      obtain ⟨i,rfl⟩ := hs.env_index live
      simp [index,Linked]
    exact ⟨link.1,linked_put link.2 key (edit.later.linked _ record.valid.2)⟩
  · intro q hq
    by_cases same : q = l
    · rw [same,edit.written]
      exact record.later edit.later
    · rw [edit.other a same]
      exact (hs.records q ((edit.bound _).mp hq)).later edit.later

end JsProof.JSCert.Typed.Invariant.Local
