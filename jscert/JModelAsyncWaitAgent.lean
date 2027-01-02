import JModelAsyncWaitSession

/-!
The synchronous reader binds the expanded worker template to the
same worker body and view that execute. The host's optional yield
hint does not impose an ordering on finite mailbox traces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitAgent
open Test262 Test262.AtomicAgent
open AsyncWaitSession (Seen seen_iff)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {p : AtomicAgent.Program} {out : Summary}

def Evidence (p : AtomicAgent.Program) := ∃ out, Seen false p.view p.code p.checks p.post out

theorem result_iff :
    AtomicAgent.Runs strict p out ↔ Seen false p.view p.code p.checks p.post out := by
  rw [seen_iff]
  exact ⟨fun h => ⟨h.executed,h.same,h.notice⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem file : AtomicAgent.Pass strict src ↔ Accepted sys s AtomicAgent.lex
    AtomicAgent.parse strict src Evidence := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,out,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,out,result_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,out,seen⟩
    exact ⟨ts,p,out,lex,parsed,result_iff.mpr seen⟩

theorem spawned (ok : Accepted sys s AtomicAgent.lex AtomicAgent.parse strict src Evidence)
    (little : Bool) :
    ∃ ts p text o word es last heap,
      LexedWith AtomicAgent.lex strict src ts ∧ Spawned ts p text ∧
      AsyncWaitSession.Trial false p.view p.code p.checks p.post o word es last ∧
      sent es = p.checks ∧ last.received = p.checks ∧
      Together p.view.format (p.view.data little) (p.view.counter little)
        (timeline p.view o.accesses es) Objects.DataViews.zeros heap ∧
      (p.view.counter little).read heap = 1 ∧ (p.view.data little).read heap = word := by
  obtain ⟨ts,p,lex,read,o,word,es,last,trial⟩ := accepted_iff.mp ok
  obtain ⟨text,body⟩ := generated read
  obtain ⟨printed,got,heap,log,counter,data⟩ := AsyncWaitSession.joined trial little
  exact ⟨ts,p,text,o,word,es,last,heap,lex,body,trial,printed,got,log,counter,data⟩

end JsProof.JSCert.Registered.AsyncWaitAgent
