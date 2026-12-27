import Test262AsyncYieldTicksAfter

/-!
Obtain an exact budget and a complete oracle for all arrays of expected UTF-16 strings. The recorded task order follows from actual queue removals, including a possible failed assertion and error delivery.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
abbrev Runs (p : Program) (s : World) (js : List Job) (t : World) :=
  Reactions.Runs (driver p).engine s js t

theorem starts_empty {p : Program} {s : World}
    (h : (driver p).launch = some s) : s.data.path = [] := by
  obtain ⟨_,init⟩ := (AsyncEdge.sent h).1
  change launch p.form = _ at init
  cases e : p.form <;> rw [e] at init <;> injection init with eq <;>
    exact (congrArg (fun pair : State × Ops => pair.1.path) eq).symm

theorem step_event {p : Program} {s t : World} {j : Job}
    (h : (driver p).engine.handle ((driver p).engine.pop s) j = some t) :
    t.data.path = s.data.path ++ [j.1] := by
  obtain ⟨ops,step⟩ := (AsyncEdge.sent h).1
  change handle p s.tasks.fresh s.data j = some (t.data,ops) at step
  unfold handle at step
  obtain ⟨⟨y,ops'⟩,_,eq⟩ := AsyncEdge.bind_some step
  exact (congrArg (fun pair : State × Ops => pair.1.path) (Option.some.inj eq)).symm

theorem trail {p : Program} {s t : World} {js : List Job}
    (h : Runs p s js t) : t.data.path = s.data.path ++ js.map Prod.fst := by
  induction h with
  | idle => exact (List.append_nil _).symm
  | next _ step _ ih =>
    rw [ih,step_event step,List.append_assoc,List.map_cons]
    rfl

theorem cost (f : Form) : (history f).length = budget f := by cases f <;> rfl

theorem total (p : Program) :
    AsyncEdge.Total (driver p) (budget p.form) (finalData p.form (outcome p)) := by
  obtain ⟨t,run,d,_,unhandled⟩ := summary p
  obtain ⟨s,js,init,steps,_⟩ := AsyncEdge.Driver.sound run
  refine ⟨s,init,js,t,steps,?_,d,unhandled⟩
  have path := trail steps
  rw [starts_empty init,List.nil_append,d] at path
  change history p.form = _ at path
  have len := congrArg List.length path
  rw [cost,List.length_map] at len
  exact len.symm

theorem accepted_iff (p : Program) :
    accepts (finalData p.form (outcome p)) = true ↔
      (labels p.form).map Tag.text = p.expected := by
  unfold outcome
  split
  · rename_i same
    refine ⟨fun _ => same,fun _ => ?_⟩
    rw [accepts,Bool.and_eq_true]
    exact ⟨rfl,decide_eq_true ⟨rfl,rfl⟩⟩
  · rename_i bad
    refine ⟨?_,fun h => False.elim (bad h)⟩
    intro h
    rw [accepts,Bool.and_eq_true] at h
    obtain ⟨eq,_⟩ := of_decide_eq_true h.2
    change [Async.Value.testError 0] = [Async.Value.scalar .undef] at eq
    cases eq

theorem passes_iff (p : Program) :
    (driver p).Passes ↔ (labels p.form).map Tag.text = p.expected :=
  (total p).passes_iff.trans (accepted_iff p)

def check (p : Program) : Bool := (driver p).check (budget p.form)

theorem check_iff {p : Program} : check p = true ↔ (driver p).Passes :=
  (total p).check_iff.trans (total p).passes_iff.symm

theorem execution {p s js t} (h : Executed p s js t) :
    js.map Prod.fst = history p.form ∧
    t.data = finalData p.form undef ∧
    (labels p.form).map Tag.text = p.expected ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    ∀ fuel, (driver p).run fuel = some t ↔ budget p.form ≤ fuel := by
  obtain ⟨last,eq,_,_,endAt⟩ := (total p).exact
  have same := (passes_iff p).mp ⟨s,js,t,h⟩
  have good : outcome p = undef := by rw [outcome,ite_eq_left same]
  have choose := (endAt (budget p.form)).mpr (Nat.le_refl _)
  obtain ⟨first,jobs,init,steps,_⟩ := AsyncEdge.Driver.sound choose
  have start := Option.some.inj (init.symm.trans h.start)
  subst first
  have dest := (steps.deterministic h.steps).2
  subst last
  rw [good] at eq
  refine ⟨?_,eq,same,h.steps.empty,h.accepted.2,endAt⟩
  have path := trail h.steps
  rw [starts_empty h.start,List.nil_append,eq] at path
  exact path.symm

end JsProof.Test262.AsyncYieldTicks
