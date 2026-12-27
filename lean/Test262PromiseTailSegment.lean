import Test262PromiseTailDispatch

/-!
Every finite drained execution preserves prior settlements and consumes every enqueued job in order. The same shared ledger bounds wins to at most one per resolving pair, including pairs issued during assimilation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open Async (Outcome bind_some)
open PromiseMethod (Job Pair Segment Delta)
open AsyncPromiseFinally (Constructor)

variable {s t : State} {id dest : Nat} {kind : Subscription} {cap : Pair}
  {f : File} {j : Job} {a : Action} {op : Increment} {b : Siblings} {r : Outcome}

theorem register_segment (h : register s id kind = some (cap,t)) :
    Segment s.world t.world := by
  unfold register at h
  obtain ⟨⟨_,u⟩,sp,h⟩ := bind_some h
  obtain ⟨_,listen,h⟩ := bind_some h
  cases h
  have same := (lookup_result sp).2.1
  have before : s.world = u.world := congrArg AsyncPromiseFinally.State.world same.symm
  rw [before]
  exact (Segment.allocate _).trans (Segment.listen listen)

theorem resolve_segment {c : Constructor} (h : resolveFrom s c id = some (dest,t)) :
    Segment s.world t.world := by
  unfold resolveFrom at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  split at h
  · cases h; exact .refl _
  · obtain ⟨⟨_,_⟩,create,h⟩ := bind_some h
    cases h
    exact AsyncPromiseFinally.immediate_segment create

theorem cleanup_segment {reject : Bool} (h : cleanup s cap r reject = some t) :
    Segment s.world t.world := by
  unfold cleanup at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,create,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,cross,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,reg,h⟩ := bind_some h
  obtain ⟨_,adopt,h⟩ := bind_some h
  cases h
  have first := AsyncPromiseFinally.handler_segment s.core cap r 0
  exact ((((first.trans (AsyncPromiseFinally.immediate_segment create)).trans
    (resolve_segment cross)).trans (register_segment reg)).trans
      (AsyncPromiseFinally.attempt_segment adopt))

theorem assimilate_segment (h : assimilate s dest id = some t) :
    Segment s.world t.world := by
  unfold assimilate at h
  obtain ⟨⟨_,_⟩,reg,h⟩ := bind_some h
  cases h
  have log := Segment.log s.world (.dispatch dest (.promise id)) rfl (fun _ => rfl)
  exact (log.trans (Segment.issue _)).trans (register_segment reg)

theorem bumped_segment (s : State) (op : Increment) :
    Segment s.world (bumped s op).2.world := by
  rcases op with ⟨which,_|_⟩
  · exact .refl _
  · exact Segment.object _

theorem respond_segment (h : respond s cap op = some t) :
    Segment s.world t.world := by
  unfold respond at h
  obtain ⟨_,settle,h⟩ := bind_some h
  cases h
  exact (bumped_segment s op).trans (AsyncPromiseFinally.attempt_segment settle)

theorem observe_segment {notice : Notice} (h : observe s cap notice = some t) :
    Segment s.world t.world := by
  unfold observe at h
  obtain ⟨_,report,h⟩ := bind_some h
  cases h
  exact AsyncPromiseFinally.report_segment report

theorem sibling_segment (h : sibling s b cap r = some t) :
    Segment s.world t.world := by
  unfold sibling at h
  obtain ⟨second,_,h⟩ := bind_some h
  apply (AsyncPromiseFinally.handler_segment s.core cap r 1).trans
  cases second with
  | true => exact observe_segment (s := s.withCore (s.core.handler cap r 1)) (cap := cap) (notice := b.observation r) h
  | false => exact respond_segment (s := s.withCore (s.core.handler cap r 1)) (cap := cap) (op := b.action r) h

theorem dispatch_segment (h : dispatch f s a = some t) : Segment s.world t.world := by
  cases a with
  | cleanup cap r =>
    cases f with
    | cleanup _ reject _ => exact cleanup_segment (cap := cap) (r := r) (reject := reject) h
    | siblings _ _ => cases h
  | sibling cap r =>
    cases f with
    | cleanup _ _ _ => cases h
    | siblings _ b => exact sibling_segment (cap := cap) (r := r) (b := b) h
  | assimilate _ _ => exact assimilate_segment h
  | native j =>
    change recover s j = _ at h
    unfold recover at h
    obtain ⟨_,ok,h⟩ := bind_some h
    cases h
    exact AsyncPromiseFinally.native_segment ok

theorem handle_segment (h : handle f s j = some t) : Segment s.world t.world := by
  obtain ⟨_,_,ok⟩ := bind_some h
  exact dispatch_segment ok

variable {jobs : List Job}

theorem job_effects (run : Reactions.Runs f.engine s jobs t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun p => p.world.record) Delta Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  exact (handle_segment (f := f.withoutTests) (s := pop w) (j := j) h).effects

theorem job_promises (run : Reactions.Runs f.engine s jobs t) :
    ∃ added, jobs = s.world.tasks.queue ++ added ∧
      Async.Change s.world.tasks t.world.tasks added := by
  apply Async.change_history (fun p => p.world.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).world.tasks = { w.world.tasks with queue := js } := by
    change w.world.tasks.queue = j :: js at q
    change {w.world.tasks with queue := w.world.tasks.queue.tail} = _
    rw [q]
    rfl
  rw [← before]
  exact (handle_segment (f := f.withoutTests) (s := pop w) (j := j) h).tasks

theorem settled (run : Reactions.Runs f.engine s jobs t)
    (valid : id < s.world.tasks.fresh) (ready : s.world.tasks.lookup id = some (.settled r)) :
    t.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

end JsProof.Test262.PromiseTail
