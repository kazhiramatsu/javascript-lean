import Test262AsyncSpreadFacts

/-!
Successful executions consume every enqueued reaction and complete all generator requests in arrival order. The generator remains suspended at its outer yield. A success requires one passing observer and exactly one successful host signal. The fixed source budget is also the minimum number of jobs for each accepted execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
variable {p : Program} {first last : World} {jobs : List Job} {helper : Bool}

structure Post (p : Program) (first last : World) (jobs : List Job) : Prop where
  jobsFIFO : ∃ added, jobs = first.tasks.queue ++ added ∧ Async.Change first.tasks last.tasks added
  order : jobs.map Prod.fst = p.scene.order
  calls : last.data.calls = 1
  requests : last.data.replied.map Reply.id = last.data.issued.map Request.id
  initial : ∃ more, last.data.issued = p.scene.initial ++ more
  published : last.data.replied = p.scene.replies
  suspended : finished last.data.pause.frame = true
  responded : last.data.pending = []
  observed : last.data.tested = some true
  reported : last.data.signals = [Async.undef]
  idle : last.tasks.queue = []
  handled : last.tasks.unhandled = []

theorem consequence (exec : AsyncEdge.Execution p.driver first jobs last) :
    Post p first last jobs := by
  obtain ⟨inv,marks⟩ := exec.post (Consistent p.scene) Data.path Prod.fst
    (fun _ _ h => initial (p := p) h) (fun _ _ _ _ _ h => recorded (p := p) h)
  have valid : p.scene.accept last.data = true := exec.accepted.1
  unfold Scene.accept at valid
  obtain ⟨empty,called,finished,order,expected,tests,signals⟩ := of_decide_eq_true valid
  have fifo := inv.balance
  rw [empty,List.map_nil,List.append_nil] at fifo
  exact ⟨exec.queue,marks.symm.trans order,called,fifo,inv.initial,expected,finished,empty,
    tests,signals,exec.steps.empty,exec.accepted.2⟩

theorem exact_fuel (exec : AsyncEdge.Execution p.driver first jobs last) (fuel : Nat) :
    p.driver.run fuel = some last ↔ p.scene.order.length ≤ fuel := by
  have order := (consequence exec).order
  rw [← order,List.length_map]
  exact exec.replay _

theorem Program.check_iff : p.check helper = true ↔ p.Passes helper := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨mode,ok⟩
    exact ⟨beq_iff_eq.mp mode,AsyncEdge.Driver.checked ok⟩
  · rintro ⟨mode,first,jobs,last,exec⟩
    refine ⟨beq_iff_eq.mpr mode,?_⟩
    rw [AsyncEdge.Driver.check,(exact_fuel exec _).mpr (Nat.le_refl _),Option.any_some]
    exact decide_eq_true exec.accepted

theorem Program.Passes.execution (ok : p.Passes helper) :
    ∃ first last jobs, AsyncEdge.Execution p.driver first jobs last ∧ Post p first last jobs ∧
      ∀ fuel, p.driver.run fuel = some last ↔ p.scene.order.length ≤ fuel := by
  obtain ⟨_,first,jobs,last,exec⟩ := ok
  exact ⟨first,last,jobs,exec,consequence exec,exact_fuel exec⟩

theorem Program.Passes.single {form : AsyncDelegate.Form} {arr : List Values.Datum}
    {tests : List Test} {n : Nat} (ok : (Program.mk form (.single arr) tests n).Passes helper) :
    ∃ w, (Program.mk form (.single arr) tests n).driver.run 4 = some w ∧
      w.data.replied = [⟨0,undef,false⟩,⟨2,literalArray 1 arr,false⟩] ∧
      w.tasks.queue = [] ∧ w.data.signals = [Async.undef] := by
  obtain ⟨_,w,_,_,post,budget⟩ := ok.execution
  exact ⟨w,(budget 4).mpr (Nat.le_refl 4),post.published,post.idle,post.reported⟩

end JsProof.Test262.AsyncSpread
