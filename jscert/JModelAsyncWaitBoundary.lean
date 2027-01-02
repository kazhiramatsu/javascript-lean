import JModelAsyncWaitProduce
import JModelAsyncWaitExchange

/-!
This mailbox already starts active, with no shared startup counter.
Count the three received reports and the outer validation. A wrong
sequence routes a Test262Error to completion on every finished trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitBoundary
open Test262 Test262.AsyncAtomicBoundary
open Objects.DataViews (zeros)
open AsyncAtomicFast (newlyStarted)
open Flow.Linear (machine)
open Values (Text)
variable {W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String}
  {p : AsyncAtomicBoundary.Program} {little : Bool} {n : Nat}
  {es : List AtomicAgent.Event} {last : AtomicAgent.Mail} {xs : List Text}

def Worker (p : AsyncAtomicBoundary.Program) (little : Bool) (xs : List Text) :=
  ∃ k out, Flow.Runs machine (AsyncWaitProduce.run p.big little p.indices)
    (zeros,newlyStarted) xs (k,out)

theorem worker_iff : Worker p little xs ↔ reports p.indices = xs := by
  constructor
  · rintro ⟨_,_,ran⟩
    exact (AsyncWaitProduce.determined ran).1.symm
  · rintro rfl
    obtain ⟨k,out,produced⟩ := produce p.big little p.indices zeros
    exact ⟨k,out,AsyncWaitProduce.projected produced⟩

structure Trial (p : AsyncAtomicBoundary.Program) (little : Bool) (n : Nat)
    (xs : List Text) (es : List AtomicAgent.Event) (last : AtomicAgent.Mail) : Prop where
  worker : Worker p little xs
  walk : Flow.Runs machine (AsyncWaitMail.walk es) (mailbox xs) () last
  finish : Flow.Runs machine (AsyncWaitExchange.finish p.checks) last () last
  count : n = 1 + last.received.length

theorem result_iff : AsyncAtomicBoundary.Runs strict p n ↔ ∃ xs es last, Trial p little n xs es last := by
  constructor
  · intro ok
    obtain ⟨k,out,worker⟩ := ok.worker little
    obtain ⟨events,t,steps,done,same⟩ := can_finish
      (AtomicAgent.Steps.done (s := mailbox (reports p.indices)))
    refine ⟨reports p.indices,events,t,?_,AsyncWaitMail.walk_iff.mpr steps,
      AsyncWaitExchange.finish_iff.mpr ⟨done,same.trans ok.expected⟩,?_⟩
    · rw [ok.expected]
      exact ⟨k,out,AsyncWaitProduce.projected worker⟩
    · rw [ok.tests,same]
      rfl
  · rintro ⟨xs,es,t,a⟩
    cases worker_iff.mp a.worker
    obtain ⟨done,received⟩ := AsyncWaitExchange.finish_iff.mp a.finish
    have got := (delivered (AsyncWaitMail.walk_iff.mp a.walk) done).1
    have same := got.symm.trans received
    refine ⟨same,?_,?_⟩
    · rw [a.count,got]
      rfl
    · intro endian
      obtain ⟨k,out,run⟩ := (worker_iff (little := endian) (p := p)).mpr same
      exact ⟨k,out,AsyncWaitProduce.run_iff.mp run⟩

theorem observed (a : Trial p little n xs es last) : ∃ out, Passed p es last out := by
  cases worker_iff.mp a.worker
  have run : AsyncAtomicBoundary.Runs false p n :=
    (result_iff (little := little)).mpr ⟨_,es,last,a⟩
  exact run.observed (AsyncWaitMail.walk_iff.mp a.walk) (AsyncWaitExchange.finish_iff.mp a.finish).1

theorem rejected (built : Worker p little xs) (bad : xs ≠ p.checks)
    (walk : Flow.Runs machine (AsyncWaitMail.walk es) (mailbox xs) () last)
    (done : AtomicAgent.Finished last) :
    ∃ out, Consumption (AsyncAtomicAgent.availability true es) last.received p.checks out ∧
      out.calls = [[.testError 0]] := by
  cases worker_iff.mp built
  exact wrong bad (AsyncWaitMail.walk_iff.mp walk) done

def Evidence (p : AsyncAtomicBoundary.Program) (little : Bool) := ∃ n xs es t, Trial p little n xs es t

theorem file (little : Bool) : AsyncAtomicBoundary.Pass strict src ↔
    Accepted sys w AsyncAtomicBoundary.lex AsyncAtomicBoundary.parse strict src
      (fun p => Evidence p little) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,n,result_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,n,seen⟩
    exact ⟨ts,p,n,lex,parsed,result_iff.mpr seen⟩

theorem spawned (ok : Accepted sys w AsyncAtomicBoundary.lex AsyncAtomicBoundary.parse strict src
    (fun p => Evidence p little)) :
    ∃ ts p text n xs es t out, LexedWith AsyncAtomicBoundary.lex strict src ts ∧
      Spawned ts p text ∧ Trial p little n xs es t ∧ Passed p es t out := by
  obtain ⟨ts,p,lex,parsed,n,xs,es,t,trial⟩ := accepted_iff.mp ok
  obtain ⟨text,body⟩ := generated parsed
  obtain ⟨out,done⟩ := observed trial
  exact ⟨ts,p,text,n,xs,es,t,out,lex,body,trial,done⟩

end JsProof.JSCert.Registered.AsyncWaitBoundary
