import JModelDateEditFrame

/-!
A sequence is entered at its actual receiver and heap, and hands both
to its continuation. A cut through a reset protects the old date for
the entire suffix, including all subsequent comparisons and resets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateWrite
open Test262 Test262.DateSetter Objects Objects.Dates
open DateRealm (Holds Created)
open DateTable (Table Wrote Read)
open DateStatic (Ready)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {S : Type} {r : Table} {fn i j k : ObjectId} {w t u z : World S}
  {e old v out last : Epoch} {m : Method} {ns : List Epoch} {b : Birth}
  {q : DateSetter.Row} {xs ys rows : List DateSetter.Row}

def series (r : Table) : List DateSetter.Row → ObjectId → Epoch →
    Code (World S) (ObjectId × Epoch)
  | [],i,e => .done (i,e)
  | q::qs,i,e => (action r i e q).bind fun p => series r qs p.1 p.2

theorem cons :
    Runs machine (series r (q::rows) i e) w (k,last) t ↔
    ∃ j v u, Runs machine (action r i e q) w (j,v) u ∧
      Runs machine (series r rows j v) u (k,last) t := by
  rw [series,Runs.bind_iff]
  exact ⟨fun ⟨⟨j,v⟩,a,first,rest⟩ => ⟨j,v,a,first,rest⟩,
    fun ⟨j,v,a,first,rest⟩ => ⟨(j,v),a,first,rest⟩⟩

theorem append :
    Runs machine (series r (xs ++ ys) i e) w (k,last) t ↔
    ∃ j v u, Runs machine (series r xs i e) w (j,v) u ∧
      Runs machine (series r ys j v) u (k,last) t := by
  induction xs generalizing i e w with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun run => ⟨i,e,w,.done,run⟩
    · rintro ⟨_,_,_,first,last⟩
      obtain ⟨same,rfl⟩ := Runs.done_iff.mp first
      cases same
      exact last
  | cons q qs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨j,v,a,first,rest⟩
      obtain ⟨p,n,b,mid,tail⟩ := ih.mp rest
      exact ⟨p,n,b,cons.mpr ⟨j,v,a,first,mid⟩,tail⟩
    · rintro ⟨p,n,b,head,tail⟩
      obtain ⟨j,v,a,first,rest⟩ := cons.mp head
      exact ⟨j,v,a,first,ih.mpr ⟨p,n,b,rest,tail⟩⟩

theorem series_iff (pre : Ready r fn w) (obj : Holds r.realm w i e) :
    Runs machine (series r rows i e) w (j,v) t ↔ DateSetter.Sequence r fn w i e rows t j v := by
  induction rows generalizing w i e with
  | nil =>
    rw [series,Runs.done_iff]
    exact ⟨fun ⟨eq,same⟩ => by cases eq; cases same; exact .done,
      fun ran => by cases ran; exact ⟨rfl,rfl⟩⟩
  | cons q qs ih =>
    rw [cons]
    constructor
    · rintro ⟨_,_,_,first,later⟩
      have act := (action_iff pre obj).mp first
      obtain ⟨a,b,_⟩ := ready pre obj act
      exact .more act ((ih a b).mp later)
    · intro ran
      cases ran with
      | more act rest =>
        obtain ⟨a,b,_⟩ := ready pre obj act
        exact ⟨_,_,_,(action_iff pre obj).mpr act,(ih a b).mpr rest⟩

def budget : List DateSetter.Row → Nat
  | [] => 0
  | q::qs => cost q + budget qs

theorem endState (pre : Ready r fn w) (obj : Holds r.realm w i e)
    (ran : DateSetter.Sequence r fn w i e rows t j v) :
    Ready r fn t ∧ Holds r.realm t j v ∧ t.heap.nodes.length = w.heap.nodes.length + budget rows := by
  induction ran with
  | done => exact ⟨pre,obj,rfl⟩
  | more first _ ih =>
    obtain ⟨a,b,len⟩ := ready pre obj first
    obtain ⟨z,has,more⟩ := ih a b
    exact ⟨z,has,by rw [more,len,Nat.add_assoc,budget]⟩

theorem across {id : ObjectId} {o : Objects.Object}
    (pre : Ready r fn w) (obj : Holds r.realm w i e)
    (ran : DateSetter.Sequence r fn w i e rows t j v)
    (node : w.heap.node id = some o) (ne : id ≠ i) :
    t.heap.node id = some o ∧ t.internal id = w.internal id ∧ id ≠ j := by
  induction ran with
  | done => exact ⟨node,rfl,ne⟩
  | more first _ ih =>
    obtain ⟨a,b,_⟩ := ready pre obj first
    obtain ⟨next,slot,away⟩ := frame pre obj first node (.inl ne)
    obtain ⟨last,same,diff⟩ := ih a b next away
    exact ⟨last,same.trans slot,diff⟩

theorem reset (pre : Ready r fn w) (obj : Holds r.realm w i e) (changed : q.reset = some b)
    (run : Runs machine (series r (q::rows) i e) w (j,v) t) :
    Holds r.realm t i e ∧ i ≠ j := by
  obtain ⟨_,_,_,first,rest⟩ := cons.mp run
  have step := (action_iff pre obj).mp first
  obtain ⟨a,has,_⟩ := ready pre obj step
  obtain ⟨now,slot,ne⟩ := frame pre obj step obj.node (.inr (by rw [changed]; rfl))
  obtain ⟨last,same,away⟩ := across a has ((series_iff a has).mp rest) now ne
  exact ⟨⟨last,same.trans (slot.trans obj.slot),obj.valid⟩,away⟩

end JsProof.JSCert.Registered.DateWrite
