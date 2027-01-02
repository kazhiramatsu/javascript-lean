import JModelAsyncCloseStart

/-!
A completed close observes the same FIFO history and heap frame as
the iterator protocol. Pending close installs a continuation without
settling the saved completion or adding a host report.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CloseClient
open Test262 AsyncMachine
open AsyncClose (World Job)

variable {W : Type} {w : W} {s t : World} {js : List (Async.Job Job)} {p : AsyncClose.Program}

def Runs (w : W) (p : AsyncClose.Program) (s : World) (js : List (Async.Job Job)) (t : World) :=
  ∀ seed, AsyncBatch.Path w (processor p) (start p)
    (fun last => decide (last.verdict = .complete) && last.agrees p) seed s js t

theorem run_iff : Runs w p s js t ↔
    AsyncClose.launch p = some s ∧ Reactions.Runs (AsyncClose.engine p) s js t ∧
    Async.Accepted .normal t.observed ∧ AsyncClose.Post p t := by
  rw [Runs,AsyncBatch.overwrite (launch p),Bool.and_eq_true,decide_eq_true_iff,
    AsyncClose.host_iff,AsyncClose.agrees_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1.2,h.2.2.2⟩,
    fun h => ⟨h.1,h.2.1,⟨h.2.1.empty,h.2.2.1⟩,h.2.2.2⟩⟩

theorem pending {write : Bool} (blocked : p.property = .method write .pending)
    (prior : AsyncClose.Exit) (before : World) :
    (∃ v, Ends (modify fun u : World => u.suspend p prior (.object 12)) before () v ∧
      v.tasks.queue = before.tasks.queue ∧ v.h = before.h ∧ v.result = before.result ∧
      v.host.reports = before.host.reports ∧
      v.tasks.lookup before.tasks.fresh = some (.pending [.resume prior])) ∧
    ¬ Runs w p s js t := by
  obtain ⟨v,step,rest⟩ := AsyncClose.pending_subscription p prior before write blocked
  exact ⟨⟨v,modify_iff.mpr step,rest⟩,fun h => (run_iff.mp h).2.2.2.no_pending write blocked⟩

theorem throw_wins {msg : Values.Text} (h : Runs w p s js t) (raised : p.body = .raise msg) :
    t.result = some (.throwValue (.object 9)) ∧ t.outcome = some (.rejected (.testError 9)) :=
  (run_iff.mp h).2.2.2.throw_preserved raised

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    AsyncClose.Pass mode src ↔
      Accepted sys w AsyncClose.lexAll AsyncClose.parse mode src
        (fun q => ∃ first log last, Runs w q first log last ∧
          AsyncClose.Frame q first last ∧ last.host.reports.length = 1) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,q,lex,read,i,log,last,run⟩
    exact ⟨ts,q,lex,read,i,log,last,run_iff.mpr run,
      AsyncClose.frame run.1 run.2.2.2,run.2.2.1.one_done⟩
  · rintro ⟨ts,q,lex,read,i,log,last,h,_⟩
    exact ⟨ts,q,lex,read,i,log,last,run_iff.mp h⟩

end JsProof.JSCert.Registered.CloseClient
