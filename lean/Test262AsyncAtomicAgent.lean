import Test262AsyncAtomicAgentDelivery

/-!
Both modes bind the source, expanded worker, native waitAsync branch and Promise reaction trace. Every finite mailbox prefix has a completing extension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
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


open AtomicAgent (initial)

theorem Pass.observes (ok : Pass strict src) :
    ∃ tokens p text summary, LexedWith lex strict src tokens ∧ Spawned tokens p text ∧
      Runs strict p summary ∧
      ∀ little trace last, Steps (initial summary.messages) trace last → Finished last →
        ∃ out, Observed p summary little trace last out := by
  obtain ⟨ts,p,summary,tokens,ok,runs⟩ := ok
  obtain ⟨text,child⟩ := generated ok
  exact ⟨ts,p,text,summary,tokens,child,runs,fun little _ _ => runs.observed little⟩

theorem Pass.extension (ok : Pass strict src) :
    ∃ tokens p text summary, LexedWith lex strict src tokens ∧ Spawned tokens p text ∧
      Runs strict p summary ∧
      ∀ little pre now, Steps (initial summary.messages) pre now →
        ∃ tail last out, Steps now tail last ∧ Finished last ∧
          Observed p summary little (pre ++ tail) last out := by
  obtain ⟨ts,p,text,summary,lexed,child,runs,all⟩ := ok.observes
  refine ⟨ts,p,text,summary,lexed,child,runs,?_⟩
  intro little pre now walk
  obtain ⟨tail,last,more,done,_⟩ := AtomicAgent.progress walk
  obtain ⟨out,observed⟩ := all little _ _ (walk.append more) done
  exact ⟨tail,last,out,more,done,observed⟩

theorem Pass.witness (ok : Pass strict src) (little : Bool) :
    ∃ tokens p text summary trace last out,
      LexedWith lex strict src tokens ∧ Spawned tokens p text ∧ Runs strict p summary ∧
      Steps (initial summary.messages) trace last ∧ Finished last ∧
      Observed p summary little trace last out := by
  obtain ⟨ts,p,text,summary,lexed,child,runs,all⟩ := ok.extension
  obtain ⟨trace,last,out,steps,done,obs⟩ := all little _ _ Steps.done
  exact ⟨ts,p,text,summary,trace,last,out,lexed,child,runs,steps,done,obs⟩

end JsProof.Test262.AsyncAtomicAgent
