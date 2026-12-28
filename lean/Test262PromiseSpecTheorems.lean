import Test262PromiseSpecQueue

/-!
Reference interpreter soundness, completeness and extensional determinism
for the native reaction queue. The client obligation is explicit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

open Reactions (Runs)
variable {d : Driver K D} {c : Client K D} {jobs : List (Job K)} {z : D} {n : Machine K}
  {fuel : Nat} {t : World K D}

/-- The reference interpreter guarantee includes unsuccessful assertions
and residual rejections. Returning a result requires a finite derivation. -/
theorem sound (law : Implements d c) (h : d.run fuel = some t) :
    ∃ jobs n, Evaluate c jobs t.data n ∧ Represents t.tasks n ∧ jobs.length ≤ fuel := by
  obtain ⟨_,_,init,run,le⟩ := AsyncEdge.Driver.sound h
  obtain ⟨_,ev,post⟩ := start_sound law init run
  exact ⟨_,_,ev,post,le⟩

/-- Completeness is constructive. The same concrete final store is
returned for all adequate budgets. -/
theorem Evaluate.complete (ev : Evaluate c jobs z n) (law : Implements d c) :
    ∃ final, Represents final n ∧
      ∀ fuel, d.run fuel = some ⟨z,final⟩ ↔ jobs.length ≤ fuel := by
  obtain ⟨s,final,init,run,post⟩ := ev.execute law
  refine ⟨_,post,fun fuel => ?_⟩
  unfold AsyncEdge.Driver.run
  rw [init]
  constructor
  · exact fun yes => (run.budget fuel).mp ⟨_,yes⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact run.replay extra

/-- Shadowed table entries are internal. Observable client values are exact. -/
theorem result_iff (law : Implements d c) :
    (∃ tasks, d.run fuel = some ⟨z,tasks⟩) ↔
      ∃ jobs n, Evaluate c jobs z n ∧ jobs.length ≤ fuel := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,_,ev,_,le⟩ := sound law h
    exact ⟨_,_,ev,le⟩
  · rintro ⟨_,_,ev,le⟩
    obtain ⟨_,_,exactRun⟩ := ev.complete law
    exact ⟨_,(exactRun fuel).mpr le⟩

theorem check_iff (law : Implements d c) :
    d.check fuel = true ↔ ∃ jobs, Conforms c jobs ∧ jobs.length ≤ fuel := by
  unfold AsyncEdge.Driver.check
  constructor
  · intro ok
    cases run : d.run fuel with
    | none => rw [run] at ok; cases ok
    | some out =>
      rw [run,Option.any_some] at ok
      have good := of_decide_eq_true ok
      obtain ⟨_,_,ev,rep,le⟩ := sound law run
      exact ⟨_,⟨_,_,ev,(law.accept _).mp good.1,rep.clean.mp good.2⟩,le⟩
  · rintro ⟨_,⟨_,_,ev,accepted,clean⟩,le⟩
    obtain ⟨_,rep,exactRun⟩ := ev.complete law
    rw [(exactRun fuel).mpr le,Option.any_some]
    exact decide_eq_true ⟨(law.accept _).mpr accepted,rep.clean.mpr clean⟩

/-- The concrete driver witnesses the same accepted trace, even when
the client observes the precise order in which callbacks were invoked. -/
theorem Conforms.execution (h : Conforms c jobs) (law : Implements d c) :
    ∃ s t, AsyncEdge.Execution d s jobs t := by
  obtain ⟨_,_,ev,accepted,clean⟩ := h
  obtain ⟨s,final,init,path,rep⟩ := ev.execute law
  exact ⟨s,_,init,path,(law.accept _).mpr accepted,rep.clean.mpr clean⟩

theorem passes_iff (law : Implements d c) :
    d.Passes ↔ ∃ jobs, Conforms c jobs := by
  constructor
  · rintro ⟨s,js,t,h⟩
    obtain ⟨_,ev,rep⟩ := start_sound law h.start h.steps
    exact ⟨_,_,_,ev,(law.accept _).mp h.accepted.1,rep.clean.mp h.accepted.2⟩
  · rintro ⟨js,pass⟩
    obtain ⟨s,t,exec⟩ := pass.execution law
    exact ⟨s,js,t,exec⟩

/-- All derivations for a realized specification agree extensionally.
No axiom of function extensionality or choice is required. -/
theorem deterministic (law : Implements d c) {jobs' z' n'}
    (a : Evaluate c jobs z n) (b : Evaluate c jobs' z' n') :
    jobs = jobs' ∧ z = z' ∧ n.fresh = n'.fresh ∧ n.queue = n'.queue ∧
      (∀ i, n.slot i = n'.slot i) ∧ ∀ i, n.tracked i ↔ n'.tracked i := by
  obtain ⟨s,x,first,path,h⟩ := a.execute law
  obtain ⟨t,y,other,route,k⟩ := b.execute law
  cases Option.some.inj (first.symm.trans other)
  obtain ⟨trace,last⟩ := path.deterministic route
  cases last
  exact ⟨trace,rfl,h.count.symm.trans k.count,h.fifo.symm.trans k.fifo,
    fun i => (h.cells i).symm.trans (k.cells i),fun i => (h.tracker i).symm.trans (k.tracker i)⟩

end JsProof.Test262.PromiseSpec
