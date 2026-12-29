import Test262AsyncAtomicLocationRead

/-!
Host-conditional diagnostic of two distinct positions on the same block. Full-source evidence gives both success and SC counterexamples for the identical assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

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
    ∃ ts p left right, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Spawned ts p left right ∧ Runs strict p 8 ∧
      (∀ plan (cs : Progress), cs.repeated →
        ((∃ i j out, Observation p plan cs i j out) ↔ plan.branch.needs cs)) ∧
      (∀ plan (cs : Progress), cs.repeated →
        ((∃ i j out, Observation p plan cs i j out ∧ out.calls = [unit]) ↔
          (plan.right = true ∧ plan.left.timely = true) ∧ Serviced cs.right ∧ Serviced cs.left)) := by
  obtain ⟨ts,p,n,lexed,read,run⟩ := ok
  obtain ⟨left,right,spawn⟩ := generated read
  cases run.calls
  exact ⟨ts,p,left,right,lexed,read,spawn,run,run.observation_iff,run.success_iff⟩

theorem Pass.control (ok : Pass strict src) (little : Bool) (c : Control) :
    ∃ ts p t i j out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Together p.view little (project p.view false c.steps) zeros t ∧
      zeroReads p.view little t ∧ (count p.view little).read t = 2 ∧
      (record p.view c).counts = c.plan.branch.counts ∧
      (record p.view c).reports = c.plan.branch.reports ∧
      Observation p c.plan fair i j out ∧ Settled out c.plan.branch.outcome := by
  obtain ⟨ts,p,_,_,lexed,read,_,run,_⟩ := ok.classifies
  obtain ⟨t,i,j,out,control⟩ := run.control c little
  exact ⟨ts,p,t,i,j,out,lexed,read,control⟩

theorem Pass.positive (ok : Pass strict src) (x : Agent) :
    ∃ ts p i j out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Observation p (.mk x true .beforeB) fair i j out ∧
      Settled out unit ∧ (record p.view (.full x)).counts = [0,0,1,1] := by
  obtain ⟨ts,p,_,i,j,out,lexed,read,_,_,_,counts,_,done,calls⟩ := ok.control false (.full x)
  exact ⟨ts,p,i,j,out,lexed,read,done,calls,counts⟩

theorem Pass.notTooLate (ok : Pass strict src) :
    ∃ ts p i j out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Observation p (.mk .b true .between) fair i j out ∧
      Settled out unit ∧ (before p.view (.mk .b true .between)).state.waiting (point p.view .a) = [] := by
  obtain ⟨ts,p,_,i,j,out,lexed,read,_,_,_,_,_,done,calls⟩ := ok.control false .justInTime
  exact ⟨ts,p,i,j,out,lexed,read,done,calls,done.front.2.2.2.first⟩

theorem Pass.early (ok : Pass strict src) :
    ∃ ts p i j out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Observation p Control.stopB.plan fair i j out ∧ Settled out failed ∧
      (record p.view .stopB).counts = [0,0,0] ∧
      (record p.view .stopB).reports = [] := by
  obtain ⟨ts,p,_,i,j,out,lexed,read,_,_,_,counts,reports,done,calls⟩ := ok.control false .stopB
  exact ⟨ts,p,i,j,out,lexed,read,done,calls,counts,reports⟩

theorem Pass.interrupted (ok : Pass strict src) :
    ∃ ts p i j out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Observation p Control.stopA.plan fair i j out ∧ Settled out failed ∧
      (record p.view .stopA).counts = [0,0,1,0] ∧
      (record p.view .stopA).reports = [(.b,[sent 2])] := by
  obtain ⟨ts,p,_,i,j,out,lexed,read,_,_,_,counts,reports,done,calls⟩ := ok.control false .stopA
  exact ⟨ts,p,i,j,out,lexed,read,done,calls,counts,reports⟩

end JsProof.Test262.AsyncAtomicLocation
