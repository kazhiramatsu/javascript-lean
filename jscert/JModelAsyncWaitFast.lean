import JModelAsyncWaitBatch
import JModelAsyncWaitReports

/-!
Replay the same immediate result records through worker suspension,
publication, mailbox and final notification. The host timing markers
are derived from the source's awaited and direct report positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitFast
open Test262 Test262.AsyncAtomicFast
open AsyncWaitReports (Reports reports_iff)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {p : AsyncAtomicFast.Program} {rs : List Sent}

structure Trial (p : AsyncAtomicFast.Program) (rs : List Sent) : Prop where
  data : Flow.Runs machine (AsyncWaitBatch.prepare p.view p.child.context p.child.actions) 0 rs 0
  reports : ∃ t xs, Flow.Runs machine (AsyncWaitSend.send rs) newlyStarted xs t ∧
    Reports xs p.checks p.post

def Evidence (p : AsyncAtomicFast.Program) := ∃ rs, Trial p rs

theorem result_iff : AsyncAtomicFast.Runs strict p rs ↔ Trial p rs := by
  constructor
  · intro h
    obtain ⟨t,worker,_⟩ := worker_total started rs
    exact ⟨AsyncWaitBatch.prepare_iff.mpr ⟨h.worker,rfl⟩,t,_,AsyncWaitSend.publishing worker,
      reports_iff.mpr ⟨h.same,h.used,h.notify⟩⟩
  · rintro ⟨data,_,_,send,seen⟩
    cases (AsyncWaitSend.finished send).1
    obtain ⟨same,used,notify⟩ := reports_iff.mp seen
    exact ⟨(AsyncWaitBatch.prepare_iff.mp data).1,same,used,notify⟩

theorem observed (h : Trial p rs) (little : Bool)
    {events : List AtomicAgent.Event} {last : AtomicAgent.Mail}
    (trace : Flow.Runs machine (AsyncWaitMail.walk events) (AtomicAgent.initial (messages rs)) () last)
    (done : AtomicAgent.Finished last) :
    Observed p rs little events last := by
  have run : AsyncAtomicFast.Runs false p rs := result_iff.mpr h
  exact run.observed little (AsyncWaitMail.walk_iff.mp trace) done

theorem file : AsyncAtomicFast.Pass strict src ↔ Accepted sys s AsyncAtomicFast.lex
    AsyncAtomicFast.parse strict src Evidence := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,out,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,out,result_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,out,seen⟩
    exact ⟨ts,p,out,lex,parsed,result_iff.mpr seen⟩

theorem spawned (ok : Accepted sys s AsyncAtomicFast.lex AsyncAtomicFast.parse strict src Evidence)
    (little : Bool) :
    ∃ ts p text out es last, LexedWith AsyncAtomicFast.lex strict src ts ∧
      Spawned ts p text ∧ Trial p out ∧ checkpoints 0 out = expected 0 p.child.actions ∧
      AsyncWaitExchange.Completed (messages out) p.checks es last ∧ Observed p out little es last := by
  obtain ⟨ts,p,lex,parsed,out,h⟩ := accepted_iff.mp ok
  obtain ⟨text,body⟩ := generated parsed
  obtain ⟨t,xs,run,seen⟩ := h.reports
  have same := (AsyncWaitSend.finished run).1
  subst xs
  obtain ⟨es,last,mail⟩ := seen.trace
  exact ⟨ts,p,text,out,es,last,lex,body,h,(AsyncWaitBatch.prepare_iff.mp h.data).1.checkpoints 0,
    mail,observed h little mail.trace (AsyncWaitExchange.finish_iff.mp mail.reports).1⟩

end JsProof.JSCert.Registered.AsyncWaitFast
