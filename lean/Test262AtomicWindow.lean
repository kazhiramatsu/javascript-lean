import Test262AtomicWindowRead

/-!
Edition comparison. The expected A result follows on the ECMA-262 2023 synchronous path and differs under the literal 2025 unchanged-record tail. No matching wait is credited towards ordinary coverage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)
open AtomicViews (History fill)
open AtomicNotify (Waiter)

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

def Diagnostic2023 (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic2023 strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Diagnostic2023 false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds true p = true) : Diagnostic2023 true (script true raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens true,parsed,run⟩

theorem replay {strict src} (ok : Diagnostic2023 strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


theorem Diagnostic2023.outcomes (ok : Diagnostic2023 strict src) :
    ∃ ts p n, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Runs strict p n ∧ Difference p ∧ n = p.worker.arrows.length + 2 := by
  obtain ⟨ts,p,n,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,n,tokens,parsed,steps,steps.edition,steps.exactCount⟩

theorem Diagnostic2023.witness (ok : Diagnostic2023 strict src) :
    ∃ ts p n, ∃ text : Text, ∃ workerTokens : Tokens, LexedWith lex strict src ts ∧ parse ts = some p ∧
    (∀ u ∈ text, u < 128) ∧ Numeral.Scanner.Stream.Scanned part false
      (text.map Char.ofNat) workerTokens ∧ readWorker workerTokens = some (p.worker,[]) ∧
    Difference p ∧ n = p.worker.arrows.length+2 ∧
    (∀ little, ∃ h calls, Produced little p.worker p.worker.reports h calls) ∧
    (∀ schedule last, AtomicAgent.Steps (startMail p.worker.reports) schedule last →
      AtomicAgent.Finished last → Checked p last.received n) := by
  obtain ⟨ts,p,n,outer,parsed,ran⟩ := ok
  obtain ⟨_,_,text,tokens,_,_,safe,scanned,inner,_⟩ := consumed parsed
  exact ⟨ts,p,n,text,tokens,outer,parsed,safe,scanned,inner,ran.edition,
    ran.exactCount,ran.execution,ran.agrees⟩

end JsProof.Test262.AtomicWindow
