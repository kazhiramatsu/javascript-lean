import JSiteReachUpdate

/-! Occupancy of previous keys is preserved independently of any change
to the payload at the updated key. An unsuccessful guard is never a write. -/
namespace JsProof.JSCert.Typed.Reach
open Concrete Objects Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {root : Watch}

theorem move {s t : State} (eq : s = t) (h : Retains root t.val) : Retains root s.val :=
  eq.symm ▸ h

theorem put (s : State) (hs : s.val.ok = true) (l v : T) (p : Retains root s.val)
    (live : Bound (s.val.atN 0) l) (hv : v.ok = true) (same : Keeps (getObj s.val l) v) :
    Retains root (store s.val l v) := by
  obtain ⟨_,_,_,eq,_,_⟩ := Stored.Frame.isLive (Stored.typed s.property) hs
  rw [eq] at p same live ⊢
  exact p.store l v live (fun _ _ => ⟨hv,same⟩)

theorem bind (s : State) (hs : s.val.ok = true) (l v : T) (p : Retains root s.val)
    (live : Bound (s.val.atN 1) l) (step : Edited (getKey (s.val.atN 1) l) v) :
    Retains root (envWrite s.val l v) := by
  obtain ⟨_,_,_,eq,_,_⟩ := Stored.Frame.isLive (Stored.typed s.property) hs
  rw [eq] at p live step ⊢
  exact p.env l v live step

theorem objectWrite (s : State) (l : E .t_object_loc) (o : E .t_object)
    (same : o.val.ok = true → Bound (s.val.atN 0) l.val ∧ Keeps (getObj s.val l.val) o.val)
    (ok : (F.object_write_3 s l o).val.ok = true) (p : Retains root s.val) :
    Retains root (F.object_write_3 s l o).val := by
  change Retains root (op {} "object_write" [s.val,l.val,o.val])
  have ready := Site.inputs "object_write" [s.val,l.val,o.val] ok
  rw [Invariant.compute_eq (v:=store s.val l.val o.val) r373 ready rfl]
  have good := Site.first (Site.rest (Site.rest ready))
  exact put s (Site.first ready) _ _ p (same good).1 good (same good).2

theorem environmentWrite (s : State) (l : E .t_env_loc) (e : E .t_env_record)
    (live : Bound (s.val.atN 1) l.val)
    (step : e.val.ok = true → Edited (getKey (s.val.atN 1) l.val) e.val)
    (ok : (F.env_record_write_3 s l e).val.ok = true) (p : Retains root s.val) :
    Retains root (F.env_record_write_3 s l e).val := by
  change Retains root (op {} "env_record_write" [s.val,l.val,e.val])
  have ready := Site.inputs "env_record_write" [s.val,l.val,e.val] ok
  rw [Invariant.compute_eq (v:=envWrite s.val l.val e.val) r182 ready rfl]
  exact bind s (Site.first ready) _ _ p live (step (Site.first (Site.rest (Site.rest ready))))

theorem declarationWrite (s : State) (l : E .t_env_loc) (k : E .t_string)
    (m : E .t_mutability) (v : E .t_value)
    (ok : (F.env_record_write_decl_env_5 s l k m v).val.ok = true) (p : Retains root s.val) :
    Retains root (F.env_record_write_decl_env_5 s l k m v).val := by
  change Retains root (op {} "env_record_write_decl_env" [s.val,l.val,k.val,m.val,v.val])
  have ready := Site.inputs "env_record_write_decl_env" [s.val,l.val,k.val,m.val,v.val] ok
  let e := getKey (s.val.atN 1) l.val
  let next := envDecl (putKey (e.atN 0) k.val (pair m.val v.val))
  rw [Invariant.compute_eq (v:=if e.tag == "env_record_decl" then envWrite s.val l.val next else s.val)
    r183 ready rfl]
  split
  next isDecl =>
    exact bind s (Site.first ready) _ _ p (declared isDecl)
      (.inr ⟨beq_iff_eq.mp isDecl,_,rfl⟩)
  · exact p

theorem branch (t s : State) (l : E .t_env_loc) (env : E .t_decl_env_record)
    (k : E .t_string) (m : E .t_mutability) (b : E .t_bool)
    (live : Bound (s.val.atN 1) l.val ∧
      (getKey (s.val.atN 1) l.val).tag = "env_record_decl") (ok : t.val.ok = true)
    (guarded : choose (m = F.mutability_deletable_0)
      (t = F.env_record_write_3 s l (F.decl_env_record_rem_2 env k) ∧ b = F.true_0)
      (t = s ∧ b = F.false_0)) (p : Retains root s.val) : Retains root t.val := by
  unfold choose at guarded
  split at guarded
  · obtain ⟨rfl,_⟩ := guarded
    exact environmentWrite s l _ live.1 (fun good =>
      .inr ⟨live.2,_,isDeclaration good⟩) ok p
  · exact move guarded.1 p

theorem changed {k : String} {xs : List T} {s : State} {l v t : T}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some (flag (v.ok && store s.val l v == t)))
    (h : op {} k xs = yes) (ok : s.val.ok = true) (p : Retains root s.val)
    (present : v.ok = true → Bound (s.val.atN 0) l)
    (same : Keeps (getObj s.val l) v) : Retains root t := by
  have found := ((Arguments.accepts r eq).mp h).2
  rw [← (T.beq_iff _ _).mp (Bool.and_eq_true _ _ |>.mp found).2]
  have clean := (Bool.and_eq_true _ _ |>.mp found).1
  exact put s ok l v p (present clean) clean same

theorem extensible (b : E .t_bool) (s : State) (l : E .t_object_loc) (t : State)
    (h : holds (F.object_heap_set_extensible_4 b s l t)) (p : Retains root s.val) :
    Retains root t.val := by
  have ok := Site.inputs "object_heap_set_extensible" [b.val,s.val,l.val,t.val] (Site.positive h)
  exact changed (k:="object_heap_set_extensible") (xs:=[b.val,s.val,l.val,t.val])
    (s:=s) (l:=l.val) (v:=modify (getObj s.val l.val) fun o => {o with extensible:=b.val == yes})
    r348 rfl h (Site.first (Site.rest ok)) p (modifiedKnown _) (changeRecord _ _)

theorem erase (s : State) (l : E .t_object_loc) (k : E .t_string) (t : State)
    (h : holds (F.object_rem_property_4 s l k t)) (p : Retains root s.val) : Retains root t.val := by
  have ok := Site.inputs "object_rem_property" [s.val,l.val,k.val,t.val] (Site.positive h)
  obtain ⟨u,ek⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ok)))
  exact changed (k:="object_rem_property") (xs:=[s.val,l.val,k.val,t.val])
    (s:=s) (l:=l.val) (v:=modify (getObj s.val l.val) fun o => o.erase (.string u))
    r360 (by rw [ek]; rfl) h (Site.first ok) p (modifiedKnown _) (changeRecord _ _)

theorem write (s : State) (l : E .t_object_loc) (k : E .t_string)
    (d : E .t_attributes) (t : State) (h : holds (F.object_set_property_5 s l k d t))
    (p : Retains root s.val) : Retains root t.val := by
  have ok := Site.inputs "object_set_property" [s.val,l.val,k.val,d.val,t.val] (Site.positive h)
  obtain ⟨u,ek⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ok)))
  obtain ⟨a,ea⟩ := Stored.typed d.property (Site.first (Site.rest (Site.rest (Site.rest ok))))
  exact changed (k:="object_set_property") (xs:=[s.val,l.val,k.val,d.val,t.val])
    (s:=s) (l:=l.val) (v:=modify (getObj s.val l.val) fun o => o.put (.string u) a)
    r364 (by rw [ek,ea]; rfl) h (Site.first ok) p (modifiedKnown _) (changeRecord _ _)

end JsProof.JSCert.Typed.Reach
