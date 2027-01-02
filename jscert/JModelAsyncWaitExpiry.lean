import JModelAsyncWaitTimeout

/-!
A concrete empty-key trace suffices to recover the worker clause for
all initially clear waiter tables. Re-run the notification against
the post-worker table, preserving its exact timeout event history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitExpiry
open Test262 Test262.AsyncAtomicExpiry
open AsyncAtomicNotify (WaitState)
open AsyncWaitOrigin (caller key initial vacant)
open AsyncWaitReports (Reports reports_iff)
open Values (Text)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {p : AsyncAtomicExpiry.Program} {xs : List Text}

structure Trial (p : AsyncAtomicExpiry.Program) (xs : List Text) : Prop where
  shared : AtomicImmediate.admitted p.view.layout = true
  timer : ∃ t last, AsyncWaitTimeout.Trace caller key initial p.args xs t last
  reports : Reports xs p.checks p.post

def Evidence (p : AsyncAtomicExpiry.Program) := ∃ xs, Trial p xs

theorem result_iff : AsyncAtomicExpiry.Runs strict p xs ↔ Trial p xs := by
  constructor
  · intro h
    exact ⟨h.shared,(AsyncWaitTimeout.completed vacant).mpr h.worker,
      reports_iff.mpr ⟨h.same,h.used,h.notify⟩⟩
  · intro h
    obtain ⟨same,used,notify⟩ := reports_iff.mp h.reports
    exact ⟨h.shared,(AsyncWaitTimeout.completed vacant).mp h.timer,same,used,notify⟩

theorem transport (h : Trial p xs) {S : Type} (worker parent addr : Nat)
    (w : WaitState S) (empty : w.waiting addr = []) :
    ∃ t last u, AsyncWaitTimeout.Trace worker addr w p.args xs t last ∧
      Flow.Runs machine (AsyncWaitWake.dispatch parent addr p.post.limit.count)
        t.slots p.post.expected u ∧
      u.events = w.events ++ released 1 p.args ∧ u.extra = w.extra ∧
      (∀ i, u.waiting i = t.slots.waiting i) ∧ t.realm.extra = history p.args ∧
      last.queue = [] ∧ last.unhandled = [] := by
  have run : AsyncAtomicExpiry.Runs false p xs := result_iff.mpr h
  obtain ⟨t,l,trace⟩ := (AsyncWaitTimeout.completed (caller := worker) empty).mpr run.worker
  obtain ⟨u,done,rest⟩ := AsyncWaitTimeout.post empty trace parent p.post.limit.count
  rw [run.notify p.post rfl]
  exact ⟨t,l,u,trace,done,rest⟩

theorem observed (h : Trial p xs) (little : Bool)
    {events : List AtomicAgent.Event} {last : AtomicAgent.Mail}
    (trace : Flow.Runs machine (AsyncWaitMail.walk events) (AtomicAgent.initial xs) () last)
    (done : AtomicAgent.Finished last) :
    Observed p little events last := by
  have run : AsyncAtomicExpiry.Runs false p xs := result_iff.mpr h
  exact run.observed little (AsyncWaitMail.walk_iff.mp trace) done

theorem file : AsyncAtomicExpiry.Pass strict src ↔ Accepted sys s AsyncAtomicExpiry.lex
    AsyncAtomicExpiry.parse strict src Evidence := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,out,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,out,result_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,out,seen⟩
    exact ⟨ts,p,out,lex,parsed,result_iff.mpr seen⟩

theorem spawned (ok : Accepted sys s AsyncAtomicExpiry.lex AsyncAtomicExpiry.parse strict src Evidence)
    (little : Bool) :
    ∃ ts p text xs es last, LexedWith AsyncAtomicExpiry.lex strict src ts ∧
      Spawned ts p text ∧ Trial p xs ∧ AsyncWaitExchange.Completed xs p.checks es last ∧
      Observed p little es last := by
  obtain ⟨ts,p,lex,parsed,xs,h⟩ := accepted_iff.mp ok
  obtain ⟨text,body⟩ := generated parsed
  obtain ⟨es,last,mail⟩ := h.reports.trace
  exact ⟨ts,p,text,xs,es,last,lex,body,h,mail,
    observed h little mail.trace (AsyncWaitExchange.finish_iff.mp mail.reports).1⟩

end JsProof.JSCert.Registered.AsyncWaitExpiry
