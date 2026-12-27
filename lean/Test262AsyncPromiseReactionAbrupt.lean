import Test262AsyncPromiseReactionPost

/-!
The unhandled sibling example has two effects at once. The earlier write persists and a different promise is rejected. A later sibling is still runnable. The host contract independently rejects an unhandled result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Async (Outcome)

-- This theorem starts just after popping a job. The queue already
-- contains all older sibling work. A throw creates a new unhandled
-- rejection when this result promise has no subscriber. The source
-- promise and the queued sibling work retain their previous state.
theorem thrown_result {cfg : Config} {w : World} {job : Job}
    {sourceReason : Async.Value} {u : Core}
    (called : call cfg w.core job = some (.rejected sourceReason,u))
    (alone : u.tasks.lookup job.1.dest = some (.pending []))
    (distinct : job.1.dest ≠ job.1.source) :
    ∃ t, dispatch cfg w job = some t ∧
      t.core.tasks.lookup job.1.dest = some (.settled (.rejected sourceReason)) ∧
      t.core.tasks.lookup job.1.source = u.tasks.lookup job.1.source ∧
      t.core.tasks.queue = u.tasks.queue ∧
      t.core.tasks.unhandled = job.1.dest :: u.tasks.unhandled ∧
      view t.core.trace = view u.trace := by
  let result := Outcome.rejected sourceReason
  let endState := u.note (.settle job.1.dest result)
  let v := {endState with tasks := u.tasks.notify job.1.dest [] result}
  have settledNow : u.settle job.1.dest result = some v := by
    rw [Core.settle,Async.State.settle_pending alone result rfl]
    rfl
  refine ⟨push cfg w job result v,dispatch_iff.mpr ⟨result,u,v,called,settledNow,rfl⟩,
    u.tasks.put_here _ _,u.tasks.put_other _ _ _ distinct,?_,rfl,?_⟩
  · exact List.append_nil _
  · change view (u.note (.settle job.1.dest result)).trace = _
    rw [after_write]
    rfl

theorem throws_after_increment (cfg : Config) (w : World) (id dest : Nat) (link : Link)
    (input : Outcome) (cell : Counter) (rest : List Effect)
    (selected : link.select input = .callback (.inc cell :: .raise false :: rest))
    (alone : w.core.tasks.lookup dest = some (.pending [])) (distinct : dest ≠ id) :
    let job : Job := (⟨id,dest,.ordinary link⟩,input)
    let reason := Async.Value.object ((w.core.note (.increment cell)).trace.length+2)
    ∃ t, dispatch cfg w job = some t ∧
      t.core.tasks.lookup dest = some (.settled (.rejected reason)) ∧
      t.core.tasks.lookup id = w.core.tasks.lookup id ∧
      t.core.tasks.queue = w.core.tasks.queue ∧
      t.core.tasks.unhandled = dest :: w.core.tasks.unhandled ∧
      (view t.core.trace).count cell = (view w.core.trace).count cell + 1 := by
  intro job reason
  let u := (w.core.note (.increment cell)).note (.raise reason)
  have called : call cfg w.core job = some (.rejected reason,u) := by
    change some (respond cfg w.core input (link.select input)) = _
    rw [selected]
    rfl
  obtain ⟨t,step,settled,source,siblings,rejected,record⟩ :=
    thrown_result (w := w) called alone distinct
  refine ⟨t,step,settled,source,siblings,rejected,?_⟩
  rw [record]
  unfold u
  rw [after_write,after_write]
  cases cell <;> rfl

theorem failure_persists {before after : List Event}
    (failed : (view before).checks = false) :
    (view (before ++ after)).checks = false := by
  unfold view
  rw [extend]
  exact checks_stick failed

theorem successful_receivers {strict : Bool} {p : Program} {t : World}
    (ok : Success strict p t) (entry : Entry) (present : entry ∈ t.journal)
    (frame : Frame) (invoked : entry.frame = some frame) :
    frame.receiver = (if strict then Async.undef else globalValue) ∧
      frame.arguments = [PromiseMethod.value entry.job.2] ∧ frame.arguments.length = 1 :=
  (ok.post.invocations entry present).1.single invoked

end JsProof.Test262.AsyncPromiseReaction
