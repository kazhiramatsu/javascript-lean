import Test262AsyncAtomicPollRead

/-!
Host diagnostic. The callbacks have a deterministic effect once scheduled. No bound on agent progress follows from the source lifespan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)
def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Pass false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds true p = true) : Pass true (script true raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens true,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


theorem Pass.classifies (ok : Pass strict src) :
    ∃ ts p n, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      Runs strict p n ∧ ∀ order xs, Admitted p.kind order xs →
      ∃ s t u, Finished p.kind order xs s t u ∧
      ∀ start stamp before after seen late,
        Snapshot p start stamp xs s before after seen late →
        poll p start stamp seen = some (answerAt late after) := by
  obtain ⟨ts,p,n,read,parsed,run⟩ := ok
  refine ⟨ts,p,n,read,consumed parsed,run,?_⟩
  intro order xs schedule
  obtain ⟨s,t,u,done⟩ := run.total order xs schedule
  exact ⟨_,_,_,done,fun _ _ _ _ _ _ cut => cut.correct done run.expected⟩

theorem Pass.delay (ok : Pass strict src) (n : Nat) :
    ∃ ts p count, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p count ∧
      ∀ order xs, Admitted p.kind order xs →
        ∃ s t u, Finished p.kind order xs s t u ∧
          Stop p t0 s (track xs n) edge u .complete ∧
          Stop p t0 s (track xs n) past u .deadline ∧
          Stop p t0 s [] past s .deadline := by
  obtain ⟨ts,p,count,read,parsed,run⟩ := ok
  exact ⟨ts,p,count,read,parsed,run,fun _ _ schedule => run.outcomes schedule n⟩

end JsProof.Test262.AsyncAtomicPoll
