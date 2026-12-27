import Test262AsyncPromiseMixedAccept

/-!
The terminal certificate includes all subscriptions, all allocated capabilities, host checks and the actual observer invocation. No observer can be justified by an unrelated job reporting success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (State Entry every exists_of_any)
open Async (Outcome)

structure Delivered (f : File) (c : Context) (s : State) : Prop where
  result : ∃ r, s.world.tasks.lookup c.group.cap.dest = some (.settled r) ∧
    AsyncPromiseOrder.expected c.group (s.rows c.group) = some r ∧
    Satisfies f c.group s r ∧ (s.rows c.group).length = c.group.count ∧
    ∃ e ∈ s.entries, e.listener.cap = c.watcher ∧ e.arg = r
  child : s.world.tasks.lookup c.watcher.dest = some (.settled Async.unitResult)

theorem observed_ok {f : File} {c : Context} {s : State} (ok : observed f c s = true) :
    Delivered f c s := by
  unfold observed at ok
  cases result : resultAt s c.group.cap.dest with
  | none => rw [result] at ok; cases ok
  | some r =>
    rw [result] at ok
    obtain ⟨ok,child⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,seen⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,size⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨expected,sat⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨e,here,called⟩ := exists_of_any seen
    obtain ⟨token,arg⟩ := Bool.and_eq_true_iff.mp called
    exact ⟨⟨r,resultAt_iff.mp result,of_decide_eq_true expected,confirmed_ok sat,
      Nat.eq_of_beq_eq_true size,e,here,beq_iff_eq.mp token,beq_iff_eq.mp arg⟩,
      resultAt_iff.mp (of_decide_eq_true child)⟩

structure File.Post (f : File) (last : Snapshot) : Prop where
  result : Delivered f last.context last.state
  host : last.state.Host
  progress : last.state.Progress
  once : ∀ id, PromiseMethod.wins id last.state.world.trace ≤ 1
  settled : ∀ i ∈ List.range last.state.world.tasks.fresh, ∃ r,
    last.state.world.tasks.lookup i = some (.settled r)
  delivered : ∀ l ∈ last.state.listeners, last.state.Delivered l

variable {f : File} {last : Snapshot}

theorem File.Success.post (ok : f.Success last) : f.Post last := by
  obtain ⟨run,ok⟩ := ok
  unfold complete at ok
  obtain ⟨ok,slots⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,links⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,host⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨seen,prog⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨observed_ok seen,State.accepted host,State.progress_ok prog,run.atMostOnce,?_,
    fun l member => AsyncPromiseOrder.delivered_ok (every links l member)⟩
  intro i valid
  have h : (resultAt last.state i).isSome = true := every slots i valid
  cases result : resultAt last.state i with
  | none => rw [result] at h; cases h
  | some r => exact ⟨r,resultAt_iff.mp result⟩

theorem File.Success.observation (ok : f.Success last) :
    ∃ e ∈ last.state.entries,
      last.state.world.tasks.lookup last.context.group.cap.dest = some (.settled e.arg) ∧
      Satisfies f last.context.group last.state e.arg ∧
      ∃ s w answer v, observe f last.context.group s e.arg = some (answer,v) ∧
        v.attempt last.context.watcher answer = some w ∧
        e = AsyncPromiseOrder.record s e.listener e.arg w := by
  obtain ⟨_,result,_,sat,_,e,here,role,rfl⟩ := ok.post.result.result
  exact ⟨e,here,result,sat,ok.1.watched here role⟩

theorem File.Success.quiet (ok : f.Success last) (fuel : Nat) :
    (engine f last.context).run last.state fuel = some last.state :=
  Reactions.Engine.idle ok.post.host.drained fuel

end JsProof.Test262.AsyncPromiseMixed
