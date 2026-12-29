import Test262AsyncAtomicFastObservation

/-!
Expose the nonempty worker and parent protocol for arbitrary report counts in both language modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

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


theorem Pass.observes (ok : Pass strict src) :
    ∃ ts p text rs, LexedWith lex strict src ts ∧ Spawned ts p text ∧
      Runs strict p rs ∧ checkpoints 0 rs = expected 0 p.child.actions ∧
      ∀ little trace last, Steps (initial (messages rs)) trace last → Finished last →
        Observed p rs little trace last := by
  obtain ⟨ts,p,rs,tokens,ok,runs⟩ := ok
  obtain ⟨text,child⟩ := generated ok
  exact ⟨ts,p,text,rs,tokens,child,runs,runs.worker.checkpoints 0,fun little _ _ => runs.observed little⟩

theorem Pass.extension (ok : Pass strict src) :
    ∃ ts p text rs, LexedWith lex strict src ts ∧ Spawned ts p text ∧
      Runs strict p rs ∧
      ∀ little pre now, Steps (initial (messages rs)) pre now →
        ∃ tail last, Steps now tail last ∧ Finished last ∧
          Observed p rs little (pre ++ tail) last := by
  obtain ⟨ts,p,text,rs,lexed,child,runs,_,all⟩ := ok.observes
  refine ⟨ts,p,text,rs,lexed,child,runs,?_⟩
  intro little pre now walk
  obtain ⟨tail,last,more,done,_⟩ := AtomicAgent.progress walk
  exact ⟨tail,last,more,done,all little _ _ (walk.append more) done⟩

theorem Pass.witness (ok : Pass strict src) (little : Bool) :
    ∃ ts p text rs trace last,
      LexedWith lex strict src ts ∧ Spawned ts p text ∧ Runs strict p rs ∧
      Steps (initial (messages rs)) trace last ∧ Finished last ∧
      Observed p rs little trace last := by
  obtain ⟨ts,p,text,rs,lexed,child,runs,all⟩ := ok.extension
  obtain ⟨trace,last,steps,done,obs⟩ := all little _ _ Steps.done
  exact ⟨ts,p,text,rs,trace,last,lexed,child,runs,steps,done,obs⟩

end JsProof.Test262.AsyncAtomicFast
