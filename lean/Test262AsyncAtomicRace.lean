import Test262AsyncAtomicRaceRead
import Test262AsyncAtomicRaceRecovery

/-!
Diagnostic profile for a scheduling-sensitive assertion. Pass states that both success and failure are modeled for the authenticated source. It does not grant an unconditional Test262 pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit Reading Started)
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
    ∃ ts p code, LexedWith lex strict src ts ∧ parse ts = some p ∧ Spawned ts p code ∧
      Runs strict p 4 ∧
      (∀ polls place c r, Repeated r →
        ((∃ i out, Success p polls place c r i out) ↔ accepted place ∧ Serviced c)) ∧
      (∀ little, ∃ t, AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
        (project p.view (schedule 0 .missed)) zeros t ∧
        (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 1 ∧
        Missed p 0) := by
  obtain ⟨ts,p,n,lexed,read,run⟩ := ok
  obtain ⟨code,spawn⟩ := generated read
  cases run.tests
  exact ⟨ts,p,code,lexed,read,spawn,run,run.observation_iff,run.counterexample⟩

theorem Pass.observes (ok : Pass strict src) (ack : Acknowledged polls place)
    (c : Clock 1) (r : Polling) (again : Repeated r) (service : Serviced c) :
    ∃ ts p i out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Success p polls place c r i out ∧ out.calls = [unit] ∧
      out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  obtain ⟨ts,p,_,lexed,read,_,run,iff,_⟩ := ok.classifies
  obtain ⟨i,out,reached⟩ := (iff polls place c r again).mpr
    ⟨(run.success_iff _ _).mp (run.ack ack).calls,service⟩
  exact ⟨ts,p,i,out,lexed,read,reached,reached.reaction.calls,reached.reaction.empty,
    reached.reaction.clean⟩

theorem Pass.rejects (ok : Pass strict src) :
    ∃ ts p t s out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      applySchedule (schedule 0 .missed) clear none = (some 0,t) ∧
      t.waiting 0 = [pending 1] ∧ t.events = [] ∧
      Started p.view s ∧ Caught s out ∧ out.calls = [failed] ∧ out.ledger.unhandled = [] := by
  obtain ⟨ts,p,_,lexed,read,_,run,_⟩ := ok.classifies
  obtain ⟨t,count,rest,miss⟩ := (run.late 0).stranded
  obtain ⟨s,out,launch,closed⟩ := (run.late 0).parent
  exact ⟨ts,p,t,s,out,lexed,read,count,rest,miss,launch,closed,closed.calls,closed.clean⟩

end JsProof.Test262.AsyncAtomicRace
