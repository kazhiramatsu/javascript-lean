import JModelAsyncMixPlan

/-!
Removing the monitor retains exactly the same concrete jobs, including
adoption and report reactions. The converse preserves the extra checks
on the entry state and the recorded order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.MixedJobs
open Test262 Interleaved
open AsyncEdgeComposition (send)

variable {W : Type} {w : W} {p : Interleaved.Program} {s t : Interleaved.World}
  {js : List Interleaved.Job}

def Path (w : W) (p : Interleaved.Program) (s : Interleaved.World)
    (js : List Interleaved.Job) (t : Interleaved.World) :=
  ∀ seed, AsyncBatch.Path w (processor p) (send (setup p)) (accept p s js)
    ⟨seed,{}⟩ s js t

theorem path_iff : Path w p s js t ↔ Interleaved.Execution p s js t := by
  constructor
  · intro run
    obtain ⟨openRun,trace,accepts⟩ := AsyncBatch.path_iff.mp (run s.data)
    have ok := Flow.Linear.trace_iff.mp openRun
    rw [start] at ok
    cases h : launch p with
    | none => rw [h] at ok; cases ok
    | some v => rw [h] at ok; cases ok; exact ⟨h,trace,accepts⟩
  · rintro ⟨launch,trace,accepts⟩ seed
    refine AsyncBatch.path_iff.mpr ⟨Flow.Linear.trace_iff.mpr ?_,trace,accepts⟩
    rw [start,launch]
    rfl

theorem unmonitored (run : Path w p s js t) (seed : Interleaved.State) :
    AsyncBatch.Path w (native p) (send (setup p)) (accept p s js) ⟨seed,{}⟩ s js t := by
  obtain ⟨openRun,steps,post⟩ := AsyncBatch.path_iff.mp (run seed)
  exact AsyncBatch.path_iff.mpr ⟨openRun,Interleaved.erase steps,post⟩

theorem walk (run : Path w p s js t) {n : Nat} (kind : p.flavor = .walk n) :
    visible js = schedule n ∧ p.expected = promised (n*2) :: traces (schedule n) ∧
    (visible js).length = 2+n*4 :=
  (path_iff.mp run).walk kind

theorem frame (run : Path w p s js t) :
    (∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
    ∀ fuel, (∃ last, (concrete p).run s fuel = some last) ↔ budget p.flavor ≤ fuel :=
  ⟨(path_iff.mp run).frame,(path_iff.mp run).budget_exact⟩

def Result (w : W) (p : Interleaved.Program) :=
  ∃ s js t, Path w p s js t ∧ initialOK p.flavor s = true ∧
    ordered p.flavor js = true ∧ js.length = budget p.flavor ∧
    t.data.status = .done ∧ t.data.actual = p.expected ∧
    t.data.checked = [p.expected] ∧ t.data.reports = [[.scalar .undef]] ∧
    t.tasks.unhandled = [] ∧ t.tasks.queue = [] ∧
    ∀ i, i < t.tasks.fresh → ∃ q, t.tasks.lookup i = some (.settled q)

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    Interleaved.Pass mode src ↔ Accepted sys w Interleaved.lex Interleaved.parse mode src
      (Result w) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,s,js,t,lex,parsed,run⟩
    obtain ⟨init,order,length,_⟩ := details run
    exact ⟨ts,p,lex,parsed,s,js,t,path_iff.mpr run,init,order,length,run.observations⟩
  · rintro ⟨ts,p,lex,parsed,s,js,t,run,_⟩
    exact ⟨ts,p,s,js,t,lex,parsed,path_iff.mp run⟩

end JsProof.JSCert.Registered.MixedJobs
