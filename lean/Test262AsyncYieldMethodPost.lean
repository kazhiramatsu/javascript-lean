import Test262AsyncYieldMethodAfter

/-!
Complete execution for all observer tuples. Every successful source has the actual FIFO order, exact getter trace, completion signal, no unhandled rejection and a minimum budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
theorem starts_empty {p : Program} {s : World}
    (h : (driver p).launch = some s) : s.data.path = [] := by
  obtain ⟨_,init⟩ := (AsyncEdge.sent h).1
  change launch p.form = _ at init
  cases e : p.form with
  | caught op =>
    cases op <;> rw [e] at init <;> injection init with eq <;>
      exact (congrArg (fun pair : State × Ops => pair.1.path) eq).symm
  | _ =>
    rw [e] at init
    injection init with eq
    exact (congrArg (fun pair : State × Ops => pair.1.path) eq).symm

theorem step_event {p : Program} {s t : World} {j : Job}
    (h : (driver p).engine.handle ((driver p).engine.pop s) j = some t) :
    t.data.path = s.data.path ++ [j.1] := by
  obtain ⟨ops,step⟩ := (AsyncEdge.sent h).1
  change handle p s.tasks.fresh s.data j = some (t.data,ops) at step
  unfold handle at step
  obtain ⟨⟨y,ops'⟩,_,eq⟩ := AsyncEdge.bind_some step
  exact (congrArg (fun pair : State × Ops => pair.1.path) (Option.some.inj eq)).symm

theorem cost (f : Form) : (history f).length = budget f := by
  rw [history,List.length_append,List.length_cons]
  rfl

theorem total (p : Program) :
    AsyncEdge.Total (driver p) (budget p.form) (finalData p.form (outcome p)) :=
  AsyncPrefix.total State.path (fun _ h => starts_empty h)
    (fun _ _ _ h => step_event h) (cost p.form) (summary p)

theorem accepted_iff (p : Program) :
    accepts p (finalData p.form (outcome p)) = true ↔ observations p.form = p.expected := by
  obtain ⟨f,expected⟩ := p
  cases f <;> simp only [accepts,finalData,decide_eq_true_iff]
  all_goals
    constructor
    · intro h
      first
      | exact h.2.1.symm
      | exact Option.some.inj h.2
    · intro matchExpected
      first
      | exact ⟨rfl,matchExpected.symm,rfl⟩
      | unfold outcome
        dsimp only
        rw [ite_eq_left matchExpected]
        exact ⟨rfl,congrArg some matchExpected⟩

theorem passes_iff (p : Program) :
    (driver p).Passes ↔ observations p.form = p.expected :=
  (total p).passes_iff.trans (accepted_iff p)

def check (p : Program) : Bool := (driver p).check (budget p.form)

theorem check_iff {p : Program} : check p = true ↔ (driver p).Passes :=
  (total p).check_iff.trans (total p).passes_iff.symm

theorem execution {p s js t} (h : Executed p s js t) :
    js.map Prod.fst = history p.form ∧
    t.data = finalData p.form undef ∧ observations p.form = p.expected ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    ∀ n, (driver p).run n = some t ↔ budget p.form ≤ n := by
  have data := AsyncPrefix.data_unique (total p) h
  have ok := (passes_iff p).mp ⟨s,js,t,h⟩
  rw [outcome,ite_eq_left ok] at data
  have path := AsyncPrefix.trail State.path (fun _ _ _ step => step_event step) h.steps
  rw [starts_empty h.start,List.nil_append,data] at path
  change history p.form = _ at path
  refine ⟨path.symm,data,ok,h.steps.empty,h.accepted.2,?_⟩
  have len := congrArg List.length path
  rw [List.length_map,cost] at len
  intro n
  rw [h.replay,len]

end JsProof.Test262.AsyncYieldMethod
