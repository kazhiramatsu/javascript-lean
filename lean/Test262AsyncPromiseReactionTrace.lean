import Test262AsyncPromiseReactionEffects

/-!
Each journal row records the executed job and the exact event prefix at entry and exit. Every observed ordinary call has its source-selected receiver and exactly one argument. The history includes the jobs of all listeners queued by nested callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Reactions
open Async (Outcome bind_some)

variable {cfg : Config} {s t : World} {j : Job} {jobs : List Job}

theorem registration_effect {w v : Core} {id : Nat} {target : Target}
    (step : register cfg id target w = some v) :
    (view v.trace).reads = (view w.trace).reads + (if cfg.getter && id == 0 then 1 else 0) ∧
    v.tasks.fresh = w.tasks.fresh+1 := by
  unfold register at step
  obtain ⟨_,sub,step⟩ := bind_some step
  cases step
  constructor
  · change (view (((inspect cfg id w).alloc).note (.registered id w.tasks.fresh)).trace).reads = _
    rw [after_write]
    change (view (inspect cfg id w).trace).reads = _
    unfold inspect
    cases cfg.getter && id == 0
    · rfl
    · change (view (w.note (.increment .constructorReads)).trace).reads = _
      rw [after_write]
      rfl
  · let a := (inspect cfg id w).alloc
    have fresh : a.tasks.fresh = w.tasks.fresh+1 := by
      unfold a inspect
      cases cfg.getter && id == 0 <;> rfl
    unfold Async.State.subscribe at sub
    obtain ⟨p,_,sub⟩ := bind_some sub
    cases p <;> cases sub <;> exact fresh

structure Recorded (cfg : Config) (entry : Entry) : Prop where
  selected : entry.frame = activation cfg.strict entry.job
  executed : ∃ start middle last, entry.prior = start.trace ∧
    call cfg start entry.job = some (entry.result,middle) ∧
    middle.settle entry.job.1.dest entry.result = some last ∧ entry.after = last.trace

theorem Recorded.single {entry : Entry} {frame : Frame}
    (h : Recorded cfg entry) (invoked : entry.frame = some frame) :
    frame.receiver = (if cfg.strict then Async.undef else globalValue) ∧
    frame.arguments = [PromiseMethod.value entry.job.2] ∧ frame.arguments.length = 1 :=
  one_argument (h.selected.symm.trans invoked)

theorem Recorded.extendsLog {entry : Entry} (h : Recorded cfg entry) :
    ∃ effects, entry.after = entry.prior ++ effects ∧
      view entry.after = effects.foldl View.next (view entry.prior) := by
  obtain ⟨_,_,_,prior,callStep,settleStep,after⟩ := h.executed
  obtain ⟨effects,added⟩ := ((Segment.call callStep).trans (Segment.settle settleStep)).writes
  refine ⟨effects,after.trans (added.trans (by rw [prior])),?_⟩
  rw [after,added,prior]
  exact extend _ _ _

structure Journal (cfg : Config) (before : List Event) (history : List Job)
    (rows : List Entry) (after : List Event) : Prop where
  jobs : rows.map Entry.job = history
  extendsLog : ∃ log, after = before ++ log
  cut : ∀ entry ∈ rows, Recorded cfg entry ∧
    ∃ left right, entry.prior = before ++ left ∧ after = entry.after ++ right

theorem journal (run : Runs (machine cfg) s jobs t) :
    ∃ rows, t.journal = s.journal ++ rows ∧ Journal cfg s.core.trace jobs rows t.core.trace := by
  induction run with
  | idle =>
    exact ⟨[],(List.append_nil _).symm,rfl,⟨[],(List.append_nil _).symm⟩,fun _ h => nomatch h⟩
  | @next w v u j rest history _ step _ ih =>
    obtain ⟨out,middle,last,callStep,settleStep,eq⟩ :=
      dispatch_iff.mp (show dispatch cfg (pop w) j = some v from step)
    obtain ⟨rows,log,trace⟩ := ih
    let first : Entry := ⟨j,activation cfg.strict j,w.core.trace,last.trace,out⟩
    have record : Recorded cfg first :=
      ⟨rfl,(pop w).core,middle,last,rfl,callStep,settleStep,rfl⟩
    obtain ⟨newEvents,firstLog,_⟩ := record.extendsLog
    subst v
    change Journal cfg last.trace history rows u.core.trace at trace
    obtain ⟨more,after⟩ := trace.extendsLog
    refine ⟨first :: rows,?_,?_,?_,?_⟩
    · change u.journal = (w.journal ++ [first]) ++ rows at log
      rw [log,List.append_assoc]
      rfl
    · rw [List.map_cons,trace.jobs]
    · refine ⟨newEvents ++ more,?_⟩
      change last.trace = w.core.trace ++ newEvents at firstLog
      rw [after,firstLog,List.append_assoc]
    · intro entry member
      cases member with
      | head => exact ⟨record,[],more,(List.append_nil _).symm,after⟩
      | tail _ later =>
        obtain ⟨recorded,l,r,old,eq⟩ := trace.cut entry later
        change last.trace = w.core.trace ++ newEvents at firstLog
        exact ⟨recorded,newEvents ++ l,r,by rw [old,firstLog,List.append_assoc],eq⟩

theorem changes (run : Runs (machine cfg) s jobs t) :
    ∃ added, jobs = s.core.tasks.queue ++ added ∧
      Async.Change s.core.tasks t.core.tasks added := by
  apply Async.change_history (fun w => w.core.tasks) (fun _ => rfl) _ run
  intro w v j js q step
  have before : (pop w).core.tasks = { w.core.tasks with queue := js } := by
    change w.core.tasks.queue = j :: js at q
    change { w.core.tasks with queue := w.core.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (dispatched (cfg := cfg) (w := pop w) (j := j) step).localTasks

theorem fifo {id : Nat} {ks : List Reaction}
    (run : Runs (machine cfg) s jobs t)
    (valid : id < s.core.tasks.fresh) (waiting : s.core.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.core.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.core.tasks.lookup id = some (.settled r) ∧
      jobs = s.core.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := changes run
  rcases change.waiting valid waiting with remains | ⟨r,l,f,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,f,ok,done,by rw [q,order]⟩

theorem settled {id : Nat} {r : Outcome}
    (run : Runs (machine cfg) s jobs t) (valid : id < s.core.tasks.fresh)
    (ready : s.core.tasks.lookup id = some (.settled r)) :
    t.core.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := changes run
  exact change.retain valid ready

end JsProof.Test262.AsyncPromiseReaction
