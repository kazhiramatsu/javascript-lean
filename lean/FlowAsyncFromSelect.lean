import FlowAsyncFromSetup

/-! When a collector captures a ready input during launch, the client
processor may depend on that capture. Select it using the actual state
after the launch. A fresh jump into another initialized store is excluded. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}
variable {R : Type} {f : Machine K S → Handler K S}
  {model : Machine K S → AsyncFromSync.Client K S}

def Selected (h : ∀ s, Handles (f s) (model s)) (seed : Flow.Linear.Query.Op R)
    (start : R → Machine K S) (x : Command K S)
    (valid : Machine K S → Bool) (n : Nat) (t : Machine K S) : Prop :=
  ∃ r u js, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start seed ())
        (Flow.VM.start (.done r) ()) ∧
    Trace (h u) x valid (start r) u js t ∧ js.length ≤ n

theorem selected_iff {h : ∀ s, Handles (f s) (model s)} {seed : Flow.Linear.Query.Op R}
    {start : R → Machine K S} {x : Command K S}
    {valid : Machine K S → Bool} {n : Nat} {t : Machine K S} :
    Selected h seed start x valid n t ↔
      ∃ u js, launchWith seed start x = some u ∧
        Reactions.Runs (AsyncFromSync.engine (model u)) u js t ∧
          js.length ≤ n ∧ valid t = true := by
  constructor
  · rintro ⟨r,u,js,init,trace,bound⟩
    obtain ⟨first,run,ok⟩ := trace_iff.mp trace
    exact ⟨u,js,by rw [launchWith,Flow.Linear.Query.trace.mp init]; exact first,run,bound,ok⟩
  · rintro ⟨u,js,first,run,bound,ok⟩
    rw [launchWith] at first
    cases hit : Flow.Linear.Query.eval seed with
    | none => rw [hit] at first; contradiction
    | some r =>
      rw [hit] at first
      exact ⟨r,u,js,Flow.Linear.Query.trace.mpr hit,trace_iff.mpr ⟨first,run,ok⟩,bound⟩

theorem Selected.unique {h : ∀ s, Handles (f s) (model s)} {seed : Flow.Linear.Query.Op R}
    {start : R → Machine K S} {x : Command K S} {valid : Machine K S → Bool}
    {n m : Nat} {t w : Machine K S}
    (a : Selected h seed start x valid n t) (b : Selected h seed start x valid m w) :
    t = w := by
  obtain ⟨r,u,js,init,first,_⟩ := a
  obtain ⟨r',v,ks,init',second,_⟩ := b
  cases Option.some.inj ((Flow.Linear.Query.trace.mp init).symm.trans
    (Flow.Linear.Query.trace.mp init'))
  cases Option.some.inj ((trace_iff.mp first).1.symm.trans (trace_iff.mp second).1)
  exact (Trace.unique first second).2.2

end JsProof.Test262.FromSyncComposition
