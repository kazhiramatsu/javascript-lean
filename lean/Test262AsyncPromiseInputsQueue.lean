import Test262AsyncPromiseInputsSetup
import Test262AsyncPromiseOrderPost

/-!
Each job receives its argument via a native listener. One fresh destination selects the custom observer. All element jobs, forwarding and final $DONE jobs use the existing order engine. The journal cuts the event trace at every actual invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (Pair World Segment Delta Job)
open Async (Outcome bind_some)
open AsyncPromiseOrder (State Listener Entry decode decoded pop Journal)

def respond (f : File) (c : Context) (s : State) (l : Listener) (r : Outcome) : Option World :=
  if l.cap = c.watcher then watch f c s r else AsyncPromiseOrder.respond s l r

def dispatch (f : File) (c : Context) (s : State) (j : Job) : Option State := do
  let l ← decode s j
  let w ← respond f c s l j.2
  return s.advance l j.2 w

def engine (f : File) (c : Context) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,pop,dispatch f c⟩

variable {f : File} {c : Context} {s t : State} {r : Outcome}

theorem dispatch_iff (s : State) (j : Job) (t : State) :
    dispatch f c s j = some t ↔
      ∃ l w, decode s j = some l ∧ respond f c s l j.2 = some w ∧ t = s.advance l j.2 w := by
  unfold dispatch
  constructor
  · intro h
    obtain ⟨l,found,h⟩ := bind_some h
    obtain ⟨w,called,h⟩ := bind_some h
    cases h
    exact ⟨l,w,found,called,rfl⟩
  · rintro ⟨l,w,found,called,rfl⟩
    rw [found]
    change (respond f c s l j.2 >>= _) = _
    rw [called]
    rfl

theorem response_effect {l : Listener} {b : World}
    (ok : respond f c s l r = some b) : Segment s.world b := by
  unfold respond at ok
  by_cases special : l.cap = c.watcher
  · rw [ite_eq_left special] at ok
    exact watch_effect ok
  · rw [ite_eq_right special] at ok
    exact AsyncPromiseOrder.response_effect ok

theorem dispatch_effect {j : Job} (ok : dispatch f c s j = some t) : Segment s.world t.world := by
  obtain ⟨_,_,_,response,rfl⟩ := (dispatch_iff s j t).mp ok
  exact response_effect response

variable {history : List Job}

theorem job_effects (run : Reactions.Runs (engine f c) s history t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ x y => x.trans y)
  intro w v j js _ step
  exact (dispatch_effect (s := pop w) (j := j) step).effects

theorem job_promises (run : Reactions.Runs (engine f c) s history t) :
    ∃ added, history = s.world.tasks.queue ++ added ∧
      Async.Change s.world.tasks t.world.tasks added := by
  apply Async.change_history (fun w => w.world.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).world.tasks = { w.world.tasks with queue := js } := by
    change w.world.tasks.queue = j :: js at q
    change { w.world.tasks with queue := w.world.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (dispatch_effect (s := pop w) (j := j) h).tasks

theorem settled {id : Nat} (run : Reactions.Runs (engine f c) s history t)
    (valid : id < s.world.tasks.fresh) (ready : s.world.tasks.lookup id = some (.settled r)) :
    t.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List PromiseMethod.Tag} (run : Reactions.Runs (engine f c) s history t)
    (valid : id < s.world.tasks.fresh) (pending : s.world.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.world.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.world.tasks.lookup id = some (.settled r) ∧
      history = s.world.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid pending with remains | ⟨r,l,b,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,b,ok,done,by rw [q,order]⟩


theorem timeline {s t : State} {jobs : List Job} (run : Reactions.Runs (engine f c) s jobs t) :
    t.listeners = s.listeners ∧ t.groups = s.groups ∧
    ∃ added, t.entries = s.entries ++ added ∧ jobs = added.map Entry.job ∧
      Journal s.listeners s.world.sequence s.world.trace added t.world.sequence t.world.trace := by
  induction run with
  | idle _ => exact ⟨rfl,rfl,[],(List.append_nil _).symm,rfl,.nil⟩
  | @next s t u j _ _ _ called _ ih =>
    obtain ⟨l,w,read,response,eq⟩ := (dispatch_iff (pop s) j t).mp called
    subst t
    obtain ⟨member,tag⟩ := decoded read
    obtain ⟨delta,tr,seq,_⟩ := (response_effect response).effects.events
    let e := AsyncPromiseOrder.record (pop s) l j.2 w
    have jobEq : e.job = j := by
      change (l.tag,j.2) = j
      rw [tag]
    obtain ⟨same,groups,es,added,jobs,steps⟩ := ih
    refine ⟨same,groups,e::es,?_,?_,.next (delta := delta) member rfl seq ?_⟩
    · change u.entries = (s.entries ++ [e]) ++ es at added
      rw [added,List.append_assoc]
      rfl
    · rw [List.map_cons,jobEq,jobs]
    · change w.trace = s.world.trace ++ delta at tr
      rw [← tr]
      exact steps

end JsProof.Test262.AsyncPromiseInputs
