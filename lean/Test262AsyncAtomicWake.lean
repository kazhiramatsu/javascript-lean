import Test262AsyncAtomicWakeRead
import Test262AsyncAtomicWakeObservation

/-!
Diagnostic only. Source acceptance certifies the conditional result and failure branches. Completed traces depend on a serviced timer and reactions, and agreement of the reported duration with the threshold.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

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
    ∃ ts p n text, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Spawned ts p text ∧ Runs strict p n ∧
      ∀ c r, Measured c r → ∀ place, decideRoute p r place = some .passed ↔
        r.lapse = some true ∧ ¬ (place = .beforeWait ∧ p.op ≠ none ∧ p.op ≠ some .band) := by
  obtain ⟨ts,p,n,read,parsed,run⟩ := ok
  obtain ⟨text,code⟩ := generated parsed
  exact ⟨ts,p,n,text,read,parsed,code,run,fun _ _ => run.success_iff⟩

theorem Pass.counterexamples (ok : Pass strict src) :
    ∃ ts p n, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p n ∧
      ∀ little first second i j,
        Observed p boundary atLimit .asleep little first second i j .passed ∧
        Observed p short tooSoon .asleep little first second i j .tooShort ∧
        (result p.op ≠ 0 →
          Observed p boundary atLimit .beforeWait little first second i j .wrongStatus ∧
          Observed p short tooSoon .beforeWait little first second i j .tooShort) := by
  obtain ⟨ts,p,n,read,parsed,run⟩ := ok
  exact ⟨ts,p,n,read,parsed,run,fun little first second i j =>
    ⟨run.passes lower_edge.1 lower_edge.2 .asleep rfl little first second i j,
      (run.tooShort short_edge.1 short_edge.2 .asleep little first second i j).1,
      fun changed => (run.race changed little first second i j).2⟩⟩

end JsProof.Test262.AsyncAtomicWake
