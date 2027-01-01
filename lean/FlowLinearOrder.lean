import FlowLinearPause

/-! A schedule fixes the observable label of each dequeue. No injectivity
of the labels is required. The actual jobs, including captured handlers,
are retained when pausing and resuming at an arbitrary index. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.LinearJobs.Launch

variable {S C J L : Type} [DecidableEq L]

def Ordered (op : Flow.Linear.Code S C) (proc : C → Processor S J) (label : J → L)
    (order : List L) (s : S) (c : C) (first : S) (jobs : List J) (t : S) :=
  Checked op proc (fun _ _ => order.length)
    (fun _ _ xs => [fun _ => decide (xs.map label = order)]) s c first jobs t

variable {op : Flow.Linear.Code S C} {proc : C → Processor S J} {label : J → L}
  {order : List L} {s first t u : S} {c : C} {jobs : List J} {n : Nat}

theorem ordered_iff :
    Ordered op proc label order s c first jobs t ↔ Flow.Linear.effect op s = some (c,first) ∧
      Reactions.Runs (proc c).fifo first jobs t ∧ jobs.map label = order := by
  rw [Ordered,checked_iff,trace_iff,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨setup,run,_⟩,same⟩; exact ⟨setup,run,same⟩
  · rintro ⟨setup,run,same⟩
    exact ⟨⟨setup,run,by rw [← same,List.length_map]; exact Nat.le_refl _⟩,same⟩

theorem Ordered.cost (full : Ordered op proc label order s c first jobs t) :
    (proc c).fifo.run first n = some t ↔ order.length ≤ n := by
  have labels := (ordered_iff.mp full).2.2
  rw [← labels,List.length_map]
  exact (checked_iff.mp full).1.budget n

theorem Ordered.pause (full : Ordered op proc label order s c first jobs t) :
    (∃ v, Cut op proc s c first n v) ↔ n ≤ order.length := by
  rw [← (ordered_iff.mp full).2.2,List.length_map]
  exact Checked.has_cut full

theorem Ordered.resume (full : Ordered op proc label order s c first jobs t)
    (paused : Cut op proc s c first n u) :
    Reactions.Runs (proc c).fifo u (jobs.drop n) t ∧
      (jobs.drop n).map label = order.drop n := by
  refine ⟨(paused.suffix full).2.2.2,?_⟩
  rw [← (ordered_iff.mp full).2.2,List.map_drop]

end JsProof.Test262.LinearJobs.Launch
