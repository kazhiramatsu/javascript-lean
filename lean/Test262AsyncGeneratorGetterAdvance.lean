import Test262AsyncGeneratorGetterEngine

/-!
No getter changes the internal payload of the broken promise. The capability and FIFO facts hold for all complete executions, including failures of client assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (Job Segment)

theorem enacted {w : PromiseMethod.World} {a : Plan} {t : State}
    (ok : enact w a = some t) : Segment w t.world := by
  unfold enact at ok
  obtain ⟨_,ops,ok⟩ := Async.bind_some ok
  cases ok
  exact executed ops

theorem step_segment {s t : State} {p : Program} {j : Job}
    (ok : handle p s j = some t) : Segment s.world t.world := by
  unfold handle at ok
  obtain ⟨_,_,step⟩ := Async.bind_some ok
  exact enacted step

theorem launch_segment {p : Program} {s : State} (ok : p.launch = some s) :
    Segment {} s.world := by
  unfold Program.launch at ok
  obtain ⟨_,setup,ok⟩ := Async.bind_some ok
  obtain ⟨_,_,ok⟩ := Async.bind_some ok
  obtain ⟨_,_,ok⟩ := Async.bind_some ok
  exact (executed setup).trans (enacted ok)

theorem launched {p : Program} {s : State} (ok : p.launch = some s) :
    p.position.broken < s.world.tasks.fresh ∧
    s.world.tasks.lookup p.position.broken =
      some (.settled (.fulfilled (.scalar p.source.original))) := by
  obtain ⟨source,position,msg⟩ := p
  cases position <;> cases ok <;> exact ⟨Nat.le_of_ble_eq_true rfl,rfl⟩

theorem job_promises {p : Program} {s t : State} {js : List Job}
    (run : Reactions.Runs p.engine s js t) :
    ∃ added, js = s.world.tasks.queue ++ added ∧
      Async.Change s.world.tasks t.world.tasks added := by
  apply Async.change_history (fun w => w.world.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).world.tasks = { w.world.tasks with queue := js } := by
    change w.world.tasks.queue = j :: js at q
    change {w.world.tasks with queue := w.world.tasks.queue.tail} = _
    rw [q]
    rfl
  rw [← before]
  exact (step_segment (s := pop w) (p := p) (j := j) h).tasks

end JsProof.Test262.AsyncGeneratorGetter
