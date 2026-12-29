import Test262AtomicAgentRead

/-!
Synchronous single-worker Test262 Scripts. Both the parent and the generated child are parsed in Lean. Every finished schedule delivers the expected results, and a matching execution exists for either byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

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


theorem Pass.worker (ok : Pass strict src) :
    ∃ tokens p text out, LexedWith lex strict src tokens ∧ Spawned tokens p text ∧
      Runs strict p out ∧
      ∀ trace last, Steps (initial out.messages) trace last → Finished last →
        last.received = p.checks ∧ sent trace = p.checks := by
  obtain ⟨ts,p,out,tokens,ok,runs⟩ := ok
  obtain ⟨text,child⟩ := generated ok
  refine ⟨ts,p,text,out,tokens,child,runs,?_⟩
  intro trace last walk done
  exact ⟨(received_all walk done).trans runs.same,(published walk done).trans runs.same⟩

theorem Pass.witness (ok : Pass strict src) (little : Bool) :
    ∃ tokens p text out trace last heap,
      LexedWith lex strict src tokens ∧ Spawned tokens p text ∧ Runs strict p out ∧
      Steps (initial out.messages) trace last ∧ Finished last ∧ last.received = p.checks ∧
      Together p.view.format (p.view.data little) (p.view.counter little)
        (timeline p.view out.accesses trace) zeros heap ∧ (p.view.counter little).read heap = 1 := by
  obtain ⟨tokens,p,text,out,lexed,generated,runs,_⟩ := ok.worker
  obtain ⟨trace,last,heap,walk,done,same,shared,flag,_⟩ :=
    runs.executed.finishes Steps.done little
  exact ⟨tokens,p,text,out,trace,last,heap,lexed,generated,runs,walk,done,same.trans runs.same,
    shared,flag⟩

end JsProof.Test262.AtomicAgent
