import Test262AsyncYieldStarLaw

/-!
Every normalized schedule is witnessed by a unique finite execution on the ordinary FIFO engine. Each old settlement survives, and every batch of notifications appears in the consumed history in subscriber order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open AsyncEdge (bind_some)
def Program.run (f : Program) : Option World := do
  walk f.engine (← f.launch) f.order

def Program.Execution (f : Program) (t : World) :=
  ∃ s jobs, f.launch = some s ∧ Reactions.Runs f.engine s jobs t ∧ jobs.map label = f.order

theorem Program.run_iff {f : Program} {t : World} : f.run = some t ↔ f.Execution t := by
  constructor
  · intro h
    obtain ⟨s,launch,h⟩ := bind_some h
    obtain ⟨jobs,r,events⟩ := walk_iff.mp h
    exact ⟨s,jobs,launch,r,events⟩
  · rintro ⟨s,jobs,launch,r,events⟩
    rw [run,launch]
    exact walk_iff.mpr ⟨jobs,r,events⟩

theorem Program.Execution.unique {f : Program} {t u : World}
    (a : f.Execution t) (b : f.Execution u) : t = u :=
  Option.some.inj ((Program.run_iff.mpr a).symm.trans (Program.run_iff.mpr b))

theorem Program.Execution.budget {f : Program} {t s : World}
    (run : f.Execution t) (launch : f.launch = some s) (n : Nat) :
    (∃ u, f.engine.run s n = some u) ↔ f.order.length ≤ n := by
  obtain ⟨_,jobs,first,r,steps⟩ := run
  rw [launch] at first
  cases first
  rw [← steps,List.length_map]
  exact r.budget n



theorem Program.Execution.traces {p : Program} {t : World} (done : p.Execution t) :
    ∃ s jobs, p.launch = some s ∧ Reactions.Runs p.engine s jobs t ∧ jobs.map label = p.order ∧
      t.tasks.queue = [] ∧ ∃ added, jobs = s.tasks.queue ++ added ∧
        Async.Change s.tasks t.tasks added := by
  obtain ⟨s,jobs,start,steps,order⟩ := done
  refine ⟨s,jobs,start,steps,order,steps.empty,?_⟩
  apply Async.change_history (fun w => w.tasks) (fun _ => rfl) _ steps
  intro w v j js queue step
  have popped : (AsyncEdge.pop w).tasks = {w.tasks with queue := js} := by
    change {w.tasks with queue := w.tasks.queue.tail} = _
    change w.tasks.queue = _ at queue
    rw [queue]
    rfl
  rw [← popped]
  exact (sent step).2

theorem Program.Execution.minimum {p : Program} {t : World} (done : p.Execution t) (n : Nat) :
    p.replay n = some t ↔ p.order.length ≤ n := by
  obtain ⟨s,jobs,start,steps,order⟩ := done
  rw [replay,start,← order,List.length_map]
  constructor
  · exact fun h => (steps.budget n).mp ⟨t,h⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact steps.replay extra

end JsProof.Test262.AsyncYieldStar
