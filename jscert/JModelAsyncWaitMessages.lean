import JModelAsyncWaitAgent
import Test262AsyncAtomicAgent

/-!
The async reader expects two truthy reports. Deliver them on each
completed trace using readiness bits derived from actual polls. The
eventual settlement claim is conditional on such a finite trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitMessages
open Test262 Test262.AsyncAtomicAgent
open AtomicAgent (Summary Mail)
open AsyncWaitSession (Seen seen_iff)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {p : AsyncAtomicAgent.Program} {out : Summary}

def Observations (p : AsyncAtomicAgent.Program) (o : Summary) :=
  Seen true p.view p.code p.checks (some p.post) o ∧ ∀ x ∈ o.messages, x ≠ []

def Evidence (p : AsyncAtomicAgent.Program) := ∃ o, Observations p o

theorem result_iff : AsyncAtomicAgent.Runs strict p out ↔ Observations p out := by
  rw [Observations,seen_iff]
  constructor
  · intro ok
    refine ⟨⟨ok.executed,ok.same,ok.notify⟩,?_⟩
    rw [ok.same,Program.checks]
    intro x h
    cases h with
    | head => exact ok.first
    | tail _ tail =>
      cases tail with
      | head => exact ok.second
      | tail _ never => cases never
  · rintro ⟨⟨run,eq,notice⟩,used⟩
    rw [eq] at used
    exact ⟨run,eq,used _ (.head _),used _ (.tail _ (.head _)),notice⟩

theorem observed (ok : Observations p out) (little : Bool)
    {events : List AtomicAgent.Event} {last : Mail}
    (ran : AsyncWaitExchange.Completed out.messages p.checks events last) :
    ∃ final, Observed p out little events last final := by
  have run : AsyncAtomicAgent.Runs false p out := result_iff.mpr ok
  exact run.observed little (AsyncWaitMail.walk_iff.mp ran.trace)
    (AsyncWaitExchange.finish_iff.mp ran.reports).1

theorem file : AsyncAtomicAgent.Pass strict src ↔ Accepted sys s AsyncAtomicAgent.lex
    AsyncAtomicAgent.parse strict src Evidence := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,o,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,o,result_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,o,seen⟩
    exact ⟨ts,p,o,lex,parsed,result_iff.mpr seen⟩

theorem spawned (ok : Accepted sys s AsyncAtomicAgent.lex AsyncAtomicAgent.parse strict src Evidence)
    (little : Bool) :
    ∃ ts p text o word es last result,
      LexedWith AsyncAtomicAgent.lex strict src ts ∧ Spawned ts p text ∧
      AsyncWaitSession.Trial true p.view p.code p.checks (some p.post) o word es last ∧
      Observed p o little es last result := by
  obtain ⟨ts,p,lex,read,o,h⟩ := accepted_iff.mp ok
  obtain ⟨text,body⟩ := generated read
  obtain ⟨word,es,last,trial⟩ := h.1
  obtain ⟨result,done⟩ := observed h little trial.mailbox
  exact ⟨ts,p,text,o,word,es,last,result,lex,body,trial,done⟩

end JsProof.JSCert.Registered.AsyncWaitMessages
