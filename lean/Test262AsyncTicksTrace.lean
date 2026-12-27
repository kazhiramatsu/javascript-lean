import Test262AsyncTicksStep

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Reactions

variable {p : Program} {s t : Cursor} {fresh : Nat} {commands : List Op} {job : Job}

theorem advanced (ok : Invariant p s)
    (h : dispatch p fresh s job = some (t,commands)) : Invariant p t := by
  obtain ⟨tag,r⟩ := job
  cases tag with
  | tick =>
    cases r <;> dsimp only [dispatch] at h
    · exact tick_order ok h
    · cases h
  | compare =>
    cases r <;> dsimp only [dispatch] at h
    · exact compare_order ok h
    · cases h
  | done =>
    cases r <;> dsimp only [dispatch] at h <;> cases h <;> exact ⟨ok.order,ok.clock,ok.seen⟩
  | unwrap => dsimp only [dispatch] at h; exact unwrap_order ok h
  | resume => dsimp only [dispatch] at h; exact resume_order ok h
  | caught => dsimp only [dispatch] at h; exact recover_order ok h

variable {before after : World} {jobs : List Job}

theorem handled (h : handle p before job = some after) :
    Async.Local before.tasks after.tasks ∧
    (Invariant p before.cursor → Invariant p after.cursor) := by
  unfold handle at h
  obtain ⟨⟨cursor,ops⟩,send,more⟩ := bind_some h
  obtain ⟨_,_,waiting⟩ := bind_some more
  obtain ⟨_,added,step⟩ := bind_some waiting
  cases step
  exact ⟨issued added,fun ok => advanced ok send⟩

theorem followed (run : Runs (engine p) before jobs after)
    (start : Invariant p before.cursor) : Invariant p after.cursor := by
  refine run.post (fun s => Invariant p s.cursor) (fun s => Invariant p s.cursor)
    start ?_ (fun _ ok _ => ok)
  intro w v job js prior pending step
  exact (handled (before := pop w) (job := job) step).2 prior

theorem queue (run : Runs (engine p) before jobs after) :
    ∃ added, jobs = before.tasks.queue ++ added ∧ Async.Change before.tasks after.tasks added := by
  apply Async.change_history (fun w => w.tasks) (fun _ => rfl) _ run
  intro w v j js pending step
  have popped : (pop w).tasks = {w.tasks with queue := js} := by
    change {w.tasks with queue := w.tasks.queue.tail} = _
    change w.tasks.queue = _ at pending
    rw [pending]
    rfl
  rw [← popped]
  exact (handled (before := pop w) (job := j) step).1

end JsProof.Test262.AsyncTicks
