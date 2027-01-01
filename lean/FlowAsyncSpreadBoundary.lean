import FlowAsyncSpreadDriver
import FlowLinearTicks

/-!
The generator replies and the pending assertion job can be inspected
before applying any tests. This works even if those tests will fail.
The same intermediate world splits every accepted drain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Prefix (p : Client) := LinearJobs.Prefix (implementation p).processor

variable {p : Client} {s t last : World} {jobs : List Job}

theorem prefix_iff (n : Nat) :
    Prefix p s n t ↔ advanceJobs p.driver s n = some t := by
  unfold Prefix
  induction n generalizing s with
  | zero =>
    rw [advanceJobs,LinearJobs.prefix_zero]
    exact ⟨congrArg some,Option.some.inj⟩
  | succ n ih =>
    rw [LinearJobs.prefix_succ,advanceJobs]
    constructor
    · rintro ⟨mid,step,more⟩
      change p.driver.engine.step s = some mid at step
      rw [step]
      exact ih.mp more
    · intro run
      cases eq : p.driver.engine.step s with
      | none => rw [eq] at run; cases run
      | some mid =>
        rw [eq] at run
        exact ⟨mid,eq,ih.mpr run⟩

def Before (p : Client) (t : World) :=
  ∃ s, (∀ seed, Flow.VM.Trace expansion
    (Flow.VM.start (implementation p).start ⟨seed,{}⟩)
    (Flow.VM.start (.done ()) s)) ∧ Prefix p s p.scene.beforeCheck t

theorem before_iff : Before p t ↔ p.boundary = some t := by
  rw [AsyncSpread.Program.boundary]
  constructor
  · rintro ⟨first,started,cut⟩
    rw [((implementation p).launch first.data _).mp (Flow.Linear.trace_iff.mp (started _))]
    exact (prefix_iff _).mp cut
  · intro run
    cases eq : p.driver.launch with
    | none => rw [eq] at run; cases run
    | some first =>
      rw [eq] at run
      exact ⟨first,fun _ => Flow.Linear.trace_iff.mpr
        (((implementation p).launch _ _).mpr eq),(prefix_iff _).mpr run⟩

theorem reached (form : AsyncDelegate.Form) (scene : Scene) (tests : List AsyncSpread.Test) :
    ∃ w, Before ⟨form,scene,tests,1⟩ w ∧ w.data.replied = scene.replies ∧
      w.data.pending = [] ∧ w.data.tested = none ∧ w.data.signals = [] ∧
      w.tasks.queue.map Prod.fst = [.check scene.checkDest] := by
  obtain ⟨w,cut,checks⟩ := AsyncSpread.reached form scene tests
  exact ⟨w,before_iff.mpr cut,checks⟩

theorem remaining (cut : Before p t) (ok : Trace p s jobs last) :
    p.scene.beforeCheck ≤ jobs.length ∧
    Reactions.Runs p.driver.engine t (jobs.drop p.scene.beforeCheck) last := by
  obtain ⟨first,started,atCheck⟩ := cut
  have eq := ((implementation p).launch first.data _).mp (Flow.Linear.trace_iff.mp (started _))
  have exec := trace_iff.mp ok
  cases Option.some.inj (eq.symm.trans exec.start)
  exact atCheck.suffix exec.steps

theorem observe (run : Trace p s jobs last) :
    ∃ w, Before p w ∧ w.data.replied = p.scene.replies ∧ w.data.pending = [] ∧
      w.data.tested = none ∧ w.data.signals = [] ∧
      w.tasks.queue.map Prod.fst = [.check p.scene.checkDest] ∧
      Reactions.Runs p.driver.engine w (jobs.drop p.scene.beforeCheck) last := by
  obtain ⟨_,issued⟩ := (AsyncEdge.sent (trace_iff.mp run).start).1
  have eq := (AsyncSpread.launch_iff (p := p) |>.mp issued).2.2
  obtain ⟨form,scene,tests,count⟩ := p
  change count = 1 at eq
  subst count
  obtain ⟨w,cut,a,b,c,d,e⟩ := reached form scene tests
  exact ⟨w,cut,a,b,c,d,e,(remaining cut run).2⟩

end JsProof.Test262.AsyncSpreadComposition
