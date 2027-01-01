import JSiteReachAlloc

/-!
Record the exact alternatives for a dispatched answer and check every
state, including the one inside an abrupt reply. Divergence carries no
state. There is no catch-all case for an unknown constructor.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Outcome (base : Watch) (o : T) : Prop :=
  o = atom "out_div" ∨ ∃ s r, o = .node "out_ter" [s,r] ∧ Retains base s

def Reply (base : Watch) (r : T) : Prop :=
  (∃ s v, r = .node "specret_val" [s,v] ∧ Retains base s) ∨
  ∃ o, r = .node "specret_out" [o] ∧ Outcome base o

variable {base : Watch} {s r x : T} {a : Ty}

theorem Outcome.published (h : Retains base s) : Outcome base (.node "out_ter" [s,x]) :=
  .inr ⟨s,x,rfl,h⟩

theorem Reply.published (h : Retains base s) : Reply base (.node "specret_val" [s,x]) :=
  .inl ⟨s,x,rfl,h⟩

theorem abnormalReply (a : Ty) (o : E .t_out) (h : Outcome base o.val) :
    Reply base (abnormal a o).val :=
  .inr ⟨_,rfl,h⟩

theorem Outcome.retained (h : Outcome base (.node "out_ter" [s,x])) : Retains base s := by
  rcases h with bad|⟨t,_,eq,p⟩
  · exact absurd (congrArg T.tag bad) (by decide : "out_ter" ≠ "out_div")
  · have same : s = t := congrArg (fun z : T => z.atN 0) eq
    exact same.symm ▸ p

theorem Reply.retained (h : Reply base (.node "specret_val" [s,x])) : Retains base s := by
  rcases h with ⟨t,_,eq,p⟩|⟨_,bad,_⟩
  · have same : s = t := congrArg (fun z : T => z.atN 0) eq
    exact same.symm ▸ p
  · exact absurd (congrArg T.tag bad) (by decide : "specret_val" ≠ "specret_out")

theorem Reply.thrown (h : Reply base r) (tag : r.tag = "specret_out") :
    Outcome base (r.atN 0) := by
  rcases h with ⟨_,_,rfl,_⟩|⟨_,rfl,p⟩
  · exact absurd tag (by decide : "specret_val" ≠ "specret_out")
  · exact p

theorem outState (s : State) (r : E .t_res)
    (ok : (F.out_ter_2 s r).val.ok = true) :
    Outcome base (F.out_ter_2 s r).val ↔ Retains base s.val := by
  have ready := Site.inputs "out_ter" [s.val,r.val] ok
  change Outcome base (op {} "out_ter" [s.val,r.val]) ↔ _
  rw [Invariant.compute_eq (v:=.node "out_ter" [s.val,normal r.val]) r379 ready rfl]
  exact ⟨Outcome.retained,Outcome.published⟩

theorem outVoid (s : State) (ok : (F.out_void_1 s).val.ok = true) :
    Outcome base (F.out_void_1 s).val ↔ Retains base s.val := by
  have ready := Site.inputs "out_void" [s.val] ok
  change Outcome base (op {} "out_void" [s.val]) ↔ _
  rw [Invariant.compute_eq (v:=.node "out_ter" [s.val,result "normal"]) r380 ready rfl]
  exact ⟨Outcome.retained,Outcome.published⟩

theorem fromState (s : State) (x : T) {k : String}
    (rt : route k 2 = some (k,2,"compute"))
    (eq : compute {} k [s.val,x] = some (.node "specret_val" [s.val,r]))
    (ok : (op {} k [s.val,x]).ok = true) :
    Reply base (op {} k [s.val,x]) ↔ Retains base s.val := by
  have ready := Site.inputs _ _ ok
  rw [Invariant.compute_eq rt ready eq]
  exact ⟨Reply.retained,Reply.published⟩

theorem specret {a : Ty} (s : State) (x : E a)
    (ok : (F.specret_val_2 s x).val.ok = true) :
    Reply base (F.specret_val_2 s x).val ↔ Retains base s.val :=
  fromState (k:="specret_val") (r:=x.val) s x.val r903 rfl ok

theorem returned {a : Ty} (s : State) (x : E a)
    (ok : (F.ret_2 s x).val.ok = true) :
    Reply base (F.ret_2 s x).val ↔ Retains base s.val :=
  fromState (k:="ret") (r:=x.val) s x.val r486 rfl ok

theorem descriptor (s : State) (x : E .t_full_descriptor)
    (ok : (F.dret_2 s x).val.ok = true) :
    Reply base (F.dret_2 s x).val ↔ Retains base s.val :=
  fromState (k:="dret") (r:=x.val) s x.val r175 rfl ok

theorem value (s : State) (x : E .t_value)
    (ok : (F.vret_2 s x).val.ok = true) :
    Reply base (F.vret_2 s x).val ↔ Retains base s.val :=
  fromState (k:="vret") (r:=asVal x.val) s x.val r1018 rfl ok

theorem posted {base : T} (ok : Invariant.StateOK base) (value : Invariant.Outcome x)
    (later : Invariant.Advances base x) : Outcome base x := by
  cases value with
  | diverged => exact .inl rfl
  | terminated state _ =>
    rcases later with false | next
    · exact absurd (congrArg T.tag false) (by decide : "out_ter" ≠ "out_div")
    · exact Outcome.published (ofLater ok state next)

theorem replied {base : T} (ok : Invariant.StateOK base) (value : Invariant.Reply a x)
    (later : Invariant.ReplyAdvances base x) : Reply base x := by
  cases value with
  | returned state _ => exact Reply.published (ofLater ok state later)
  | abrupt value _ => exact .inr ⟨_,rfl,posted ok value later⟩

end JsProof.JSCert.Typed.Reach
