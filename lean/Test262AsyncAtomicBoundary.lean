import Test262AsyncAtomicBoundaryRead
import Test262AsyncAtomicBoundaryObservation

/-!
Complete source and worker correspondence. Every finite mailbox prefix has a successful extension. No quantitative delay, cross-agent clock or synchronous blocking assumption is involved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)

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


open AtomicAgent (Steps Finished)

theorem Pass.observes (ok : Pass strict src) :
    ∃ ts p code,
      LexedWith lex strict src ts ∧ parse ts = some p ∧ Spawned ts p code ∧
      Runs strict p 4 ∧
      (∀ little, ∃ k out, Produced p.big little p.indices zeros p.checks k out) ∧
      (∀ trace s, Steps (mailbox (reports p.indices)) trace s → Finished s →
        ∃ out, Passed p trace s out) ∧
      (∀ trace s, Steps (mailbox (reports p.indices)) trace s →
        ∃ more t, Steps s more t ∧ Finished t ∧ t.received = p.checks) := by
  obtain ⟨ts,p,n,lexed,read,run⟩ := ok
  obtain ⟨code,spawn⟩ := generated read
  cases run.tests
  refine ⟨_,_,_,lexed,read,spawn,run,run.worker,fun _ _ => run.observed,?_⟩
  intro trace s walk
  obtain ⟨more,t,rest,done,got⟩ := can_finish walk
  exact ⟨more,t,rest,done,got.trans run.expected⟩

theorem Pass.completes (ok : Pass strict src) :
    ∃ ts p trace s out, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Steps (mailbox (reports p.indices)) trace s ∧ Finished s ∧ Passed p trace s out := by
  obtain ⟨ts,p,_,lexed,read,_,_,_,observe,extend⟩ := ok.observes
  obtain ⟨trace,s,walk,done,_⟩ := extend [] _ .done
  obtain ⟨out,post⟩ := observe _ _ walk done
  exact ⟨ts,p,trace,s,out,lexed,read,walk,done,post⟩

end JsProof.Test262.AsyncAtomicBoundary
