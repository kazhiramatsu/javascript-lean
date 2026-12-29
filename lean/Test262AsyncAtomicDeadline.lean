import Test262AsyncAtomicDeadlineRead

/-!
ES2025 waitAsync with a finite deadline and an in-job notification. Pass.observes ties the original Script, the synchronous object assertions, the return count and the harness callback to one run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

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


theorem Pass.observes (ok : Pass strict src) (boxing : Objects.Boxing.Realm FunctionInstance.Extra)
    (caller key : Nat) (little : Bool) (s : WaitState S) (clear : s.waiting key = []) :
    ∃ ts p n start out, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      Runs strict p n ∧
      FunctionInstance.read realm exposed.result AtomicImmediate.asyncKey =
        some (.normal (.primitive (.flag true)),realm) ∧
      FunctionInstance.read realm exposed.result AtomicImmediate.valueKey =
        some (.normal (.object exposed.promise),realm) ∧
      FunctionInstance.delegate realm constructorId (.object exposed.promise) =
        some (.normal true,realm) ∧
      FunctionInstance.read realm constructorId DescriptorScripts.prototypeKey =
        some (.normal (.object promisePrototype),realm) ∧
      Objects.Lineage.objectGet boxing realm (.object exposed.promise) =
        some (.normal (.object promisePrototype),realm) ∧
      launch p caller key little s = some start ∧ Called p caller key little s start out ∧
      start.returned = n ∧ out.reports.map reported = [[]] ∧
      out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  obtain ⟨ts,p,n,tokens,parsed,runs⟩ := ok
  obtain ⟨start,out,facts⟩ := runs.effects caller key little s clear
  exact ⟨ts,p,n,start,out,tokens,consumed parsed,runs,destructured.1,destructured.2,
    inherited.2.2.1,(prototype boxing).1,(prototype boxing).2,facts⟩

end JsProof.Test262.AsyncAtomicDeadline
