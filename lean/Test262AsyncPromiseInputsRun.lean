import Test262AsyncPromiseInputsQueue

/-!
Both directions of the executable check. A recorded observation has a corresponding actual invocation with the delivered argument and its attempted result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open AsyncPromiseOrder (Entry Journal State Listener)
open PromiseMethod (Job Delta World)

def File.run (f : File) : Option Snapshot := do
  let first ← f.launch
  let last ← (engine f first.context).run first.state first.state.listeners.length
  return ⟨first.context,last⟩

def File.Execution (f : File) (last : Snapshot) : Prop :=
  ∃ s jobs, f.launch = some ⟨last.context,s⟩ ∧
    Reactions.Runs (engine f last.context) s jobs last.state ∧ jobs.length ≤ s.listeners.length

theorem File.run_iff (f : File) (last : Snapshot) : f.run = some last ↔ f.Execution last := by
  unfold run
  constructor
  · intro h
    obtain ⟨⟨c,s⟩,launch,h⟩ := Async.bind_some h
    obtain ⟨t,ran,h⟩ := Async.bind_some h
    cases h
    obtain ⟨jobs,steps,len⟩ := Reactions.Engine.sound ran
    exact ⟨s,jobs,launch,steps,len⟩
  · rintro ⟨s,jobs,launch,steps,len⟩
    rw [launch]
    change ((engine f last.context).run s s.listeners.length >>= _) = _
    obtain ⟨extra,total⟩ := Nat.exists_eq_add_of_le len
    rw [total,steps.replay extra]
    rfl

variable {f : File} {last t : Snapshot}

theorem File.Execution.unique (x : f.Execution last) (y : f.Execution t) : last = t :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

theorem File.Execution.effects (run : f.Execution last) :
    Delta (root f).world.record last.state.world.record := by
  obtain ⟨_,_,started,queue,_⟩ := run
  exact (launch_effect started).native.effects.trans (job_effects queue)

theorem File.Execution.atMostOnce (run : f.Execution last) (id : Nat) :
    PromiseMethod.wins id last.state.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := run.effects.winners
  change last.state.world.trace = log at eq
  rw [eq]
  have count : 0 + PromiseMethod.wins id log ≤ 1 := winners id
  rw [Nat.zero_add] at count
  exact count

theorem File.Execution.journal (run : f.Execution last) :
    ∃ s, f.launch = some ⟨last.context,s⟩ ∧ last.state.listeners = s.listeners ∧
      last.state.groups = s.groups ∧
      Reactions.Runs (engine f last.context) s (last.state.entries.map Entry.job) last.state ∧
      Journal s.listeners s.world.sequence s.world.trace last.state.entries
        last.state.world.sequence last.state.world.trace := by
  obtain ⟨s,_,started,queue,_⟩ := run
  have init : s.entries = [] := (launch_effect started).same
  obtain ⟨same,groups,more,events,jobs,steps⟩ := timeline queue
  rw [init,List.nil_append] at events
  refine ⟨s,started,same,groups,?_,?_⟩
  · rw [events,← jobs]; exact queue
  · rw [events]; exact steps

def Invoked (f : File) (c : Context) (e : Entry) : Prop :=
  ∃ s w, AsyncPromiseOrder.decode s e.job = some e.listener ∧
    respond f c s e.listener e.arg = some w ∧ e = AsyncPromiseOrder.record s e.listener e.arg w

theorem invoked {c : Context} {a b : State} {jobs : List Job} {e : Entry}
    (run : Reactions.Runs (engine f c) a jobs b) (here : e ∈ b.entries) :
    e ∈ a.entries ∨ Invoked f c e := by
  induction run with
  | idle _ => exact .inl here
  | @next a t b j _ _ _ step _ ih =>
    rcases ih here with prior | called
    · obtain ⟨l,w,read,response,eq⟩ := (dispatch_iff (AsyncPromiseOrder.pop a) j t).mp step
      subst t
      rcases List.mem_append.mp prior with before | event
      · exact .inl before
      · have h := List.mem_singleton.mp event
        subst e
        obtain ⟨_,tag⟩ := AsyncPromiseOrder.decoded read
        refine .inr ⟨AsyncPromiseOrder.pop a,w,?_,response,rfl⟩
        change AsyncPromiseOrder.decode _ (l.tag,j.2) = some l
        rw [tag]
        exact read
    · exact .inr called

theorem File.Execution.watched {e : Entry} (run : f.Execution last)
    (here : e ∈ last.state.entries) (cap : e.listener.cap = last.context.watcher) :
    ∃ s w r t, observer last.context.origin s e.arg f.client = some (r,t) ∧
      t.attempt last.context.watcher r = some w ∧
      e = AsyncPromiseOrder.record s e.listener e.arg w := by
  obtain ⟨first,started,_,_,queue,_⟩ := run.journal
  rcases invoked queue here with prior | ⟨s,w,_,response,entry⟩
  · have init : first.entries = [] := (launch_effect started).same
    rw [init] at prior
    cases prior
  · rw [respond,ite_eq_left cap] at response
    unfold watch at response
    obtain ⟨⟨r,t⟩,body,attempt⟩ := Async.bind_some response
    exact ⟨s,w,r,t,body,attempt,entry⟩

end JsProof.Test262.AsyncPromiseInputs
