import Test262AsyncAtomicPairRead
import Test262AsyncAtomicPairHost

/-!
Conditional two-agent diagnostic. Both registration orders and both channel orders are included. Notification without service need not deliver a single report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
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
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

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

theorem Runs.host (ok : Runs strict p n) (x : Agent) (miss : Bool) (cs : Clocks)
    (r : Polling) (again : Repeated r) :
    (∃ first i j out, Success p x (timing miss) cs r first i j out) ↔
    (issued (controlled x miss)).1 = 2 ∧ Fair cs := by
  rw [ok.observation_iff x _ cs r again,notifyWorker,wakes_iff]

/-- Progress is a separate hypothesis. A concrete fair scheduler
witnesses that the progress assumptions are jointly satisfiable. -/
theorem Runs.exists_host (ok : Runs strict p n) (x : Agent) :
    ∃ first i j out,
      Success p x (timing false) (fun y => AsyncAtomicRace.prompt y.id)
        AsyncAtomicRace.delayed first i j out :=
  (ok.host x false _ _ AsyncAtomicRace.retry.1).mpr
    ⟨(broadcasts x).1,fun _ => AsyncAtomicRace.possible _⟩


theorem Pass.classifies (ok : Pass strict src) :
    ∃ ts p left right, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Spawned ts p left right ∧ Runs strict p 5 ∧
      (∀ reg lag cs r, Repeated r →
        ((∃ first n k out, Success p reg lag cs r first n k out) ↔
          lag = .neither ∧ Fair cs)) ∧
      (∀ reg (lag : Lag), lag ≠ .neither → Lost p reg lag) := by
  obtain ⟨ts,p,n,lexed,read,run⟩ := ok
  obtain ⟨left,right,spawn⟩ := generated read
  cases run.tests
  exact ⟨ts,p,left,right,lexed,read,spawn,run,run.observation_iff,run.missed⟩

theorem Pass.observes (ok : Pass strict src) (reg first : Agent)
    (fair : Fair cs) (again : Repeated r) (order : Leads cs first) :
    ∃ ts p n k out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Success p reg .neither cs r first n k out ∧ out.calls = [unit] ∧
      out.ledger.queue = [] ∧ out.ledger.unhandled = [] ∧
      out.ledger.lookup 2 = some (.settled unit) := by
  obtain ⟨ts,p,_,_,lexed,read,_,run,_⟩ := ok.classifies
  obtain ⟨n,k,out,done⟩ := run.either reg first fair again order
  exact ⟨ts,p,n,k,out,lexed,read,done,done.effect⟩

theorem Pass.rejects (ok : Pass strict src) (little : Bool) (firstAdd reg : Agent) :
    let steps := central firstAdd reg .second
    ∃ ts p t s out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
        (project p.view false steps) zeros t ∧
      (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 2 ∧
      (issued steps).1 = 1 ∧ (issued steps).2.waiting 0 = [pending reg.other.id] ∧
      (issued steps).2.events = [sent reg.id] ∧
      Started (expected p.view) s ∧ AsyncAtomicRace.Caught s out ∧
      out.calls = [AsyncAtomicRace.failed] ∧ out.ledger.unhandled = [] := by
  obtain ⟨ts,p,_,_,lexed,read,_,run,_⟩ := ok.classifies
  obtain ⟨t,history,data,counter⟩ := run.memory little firstAdd reg .second
  obtain ⟨s,out,start,err⟩ := (run.missed reg .second (by decide)).parent
  obtain ⟨count,rest,jobs⟩ := one reg
  dsimp only
  rw [issued_eq]
  exact ⟨ts,p,t,s,out,lexed,read,history,data,counter,count,rest,jobs,start,err,
    err.calls,err.clean⟩

theorem Pass.noService (ok : Pass strict src) (reg : Agent) (r : Polling) (again : Repeated r) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      (wake reg .neither).1 = 2 ∧ ¬ ∃ first n k out,
        Success p reg .neither (fun x => AsyncAtomicRace.stalled x.id) r first n k out := by
  obtain ⟨ts,p,_,_,lexed,read,_,_,iff,_⟩ := ok.classifies
  refine ⟨ts,p,lexed,read,(full reg).1,?_⟩
  intro success
  have serviced := ((iff reg .neither _ _ again).mp success).2 .a
  exact AsyncAtomicRace.needs_service _ ((AsyncAtomicRace.completion_iff _).mpr serviced)

theorem Pass.controls (ok : Pass strict src) (little : Bool) (x : Agent) (miss : Bool)
    (cs : Clocks) (r : Polling) (again : Repeated r) :
    ∃ ts p t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
        (project p.view false (controlled x miss)) zeros t ∧
      (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 2 ∧
      ((∃ first i j out, Success p x (timing miss) cs r first i j out) ↔
        (issued (controlled x miss)).1 = 2 ∧ Fair cs) ∧
      (miss = true → Lost p x (timing miss)) := by
  obtain ⟨ts,p,_,_,lexed,read,_,run,_⟩ := ok.classifies
  obtain ⟨t,memory,d,c⟩ := physicalWorker p.view little x miss
  refine ⟨ts,p,t,lexed,read,memory,d,c,run.host x miss cs r again,?_⟩
  intro late
  subst miss
  exact run.missed x .second (by decide)

end JsProof.Test262.AsyncAtomicPair
