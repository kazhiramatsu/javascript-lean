import Test262AsyncPromiseMixedRun

/-!
Filtering the actual FIFO history to registered jobs recovers the complete user listener log. The intervening native jobs remain present in the execution and its promise-state proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (State Entry Listener decoded pop)
open PromiseMethod (Job World)
open Async (Outcome bind_some)

variable {f : File} {c : Context} {last : Snapshot} {s t : State} {jobs : List Job}

theorem timeline (run : Reactions.Runs (engine f c) s jobs t) :
    t.listeners = s.listeners ∧ t.groups = s.groups ∧
    ∃ added, t.entries = s.entries ++ added ∧ jobs.filter registered = added.map Entry.job := by
  induction run with
  | idle _ => exact ⟨rfl,rfl,[],(List.append_nil _).symm,rfl⟩
  | @next s t u j _ _ _ called _ ih =>
    have ok : handle f c (pop s) j = some t := called
    obtain ⟨same,groups,es,added,jobs⟩ := ih
    cases selected : registered j with
    | false =>
      obtain ⟨_,_,rfl⟩ := native_case selected ok
      exact ⟨same,groups,es,added,by rw [List.filter_cons,selected]; exact jobs⟩
    | true =>
      rw [handle,selected] at ok
      obtain ⟨l,w,read,_,eq⟩ := process_iff.mp ok
      subst t
      obtain ⟨_,tag⟩ := decoded read
      let e := AsyncPromiseOrder.record (pop s) l j.2 w
      have jobEq : e.job = j := by
        change (l.tag,j.2) = j
        rw [tag]
      refine ⟨same,groups,e::es,?_,?_⟩
      · change u.entries = (s.entries ++ [e]) ++ es at added
        rw [added,List.append_assoc]
        rfl
      · rw [List.filter_cons,selected,List.map_cons,jobEq,jobs]
        rfl

def Invoked (f : File) (c : Context) (e : Entry) : Prop :=
  ∃ s w, AsyncPromiseOrder.decode s e.job = some e.listener ∧
    respond f c s e.listener e.arg = some w ∧ e = AsyncPromiseOrder.record s e.listener e.arg w

theorem invoked {e : Entry} (run : Reactions.Runs (engine f c) s jobs t)
    (here : e ∈ t.entries) : e ∈ s.entries ∨ Invoked f c e := by
  induction run with
  | idle _ => exact .inl here
  | @next s t u j _ _ _ called _ ih =>
    have ok : handle f c (pop s) j = some t := called
    rcases ih here with prior | sent
    · cases selected : registered j with
      | false =>
        obtain ⟨_,_,rfl⟩ := native_case selected ok
        exact .inl prior
      | true =>
        rw [handle,selected] at ok
        obtain ⟨l,w,read,response,entry⟩ := process_iff.mp ok
        subst t
        rcases List.mem_append.mp prior with before | event
        · exact .inl before
        · have h := List.mem_singleton.mp event
          subst e
          obtain ⟨_,tag⟩ := decoded read
          refine .inr ⟨pop s,w,?_,response,rfl⟩
          change AsyncPromiseOrder.decode _ (l.tag,j.2) = some l
          rw [tag]
          exact read
    · exact .inr sent

theorem File.Execution.journal (run : f.Execution last) :
    ∃ first jobs, f.launch = some ⟨last.context,first⟩ ∧
      last.state.listeners = first.listeners ∧ last.state.groups = first.groups ∧
      Reactions.Runs (engine f last.context) first jobs last.state ∧
      jobs.filter registered = last.state.entries.map Entry.job := by
  obtain ⟨s,jobs,launch,steps,_⟩ := run
  have init : s.entries = [] := (launch_ok launch).effects.same
  obtain ⟨same,groups,es,added,order⟩ := timeline steps
  rw [init,List.nil_append] at added
  exact ⟨s,jobs,launch,same,groups,steps,by rw [added]; exact order⟩

theorem File.Execution.witness (run : f.Execution last) {e : Entry} (here : e ∈ last.state.entries) :
    Invoked f last.context e := by
  obtain ⟨first,_,launch,_,_,steps,_⟩ := run.journal
  rcases invoked steps here with prior | sent
  · have init : first.entries = [] := (launch_ok launch).effects.same
    rw [init] at prior
    cases prior
  · exact sent

theorem File.Execution.watched (run : f.Execution last) {e : Entry} (here : e ∈ last.state.entries)
    (role : e.listener.cap = last.context.watcher) :
    ∃ s w answer v, observe f last.context.group s e.arg = some (answer,v) ∧
      v.attempt last.context.watcher answer = some w ∧
      e = AsyncPromiseOrder.record s e.listener e.arg w := by
  obtain ⟨s,w,_,response,entry⟩ := run.witness here
  rw [respond,ite_eq_left role] at response
  unfold AsyncPromiseMixed.watch at response
  obtain ⟨⟨r,t⟩,body,attempt⟩ := bind_some response
  exact ⟨s,w,r,t,body,attempt,entry⟩

end JsProof.Test262.AsyncPromiseMixed
