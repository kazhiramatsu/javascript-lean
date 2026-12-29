import Test262AtomicRetryRead
import Test262AtomicRetryDelivery

/-!
Source-linked safety for blocking wait clients with no finite timeout. Retry counts are unbounded. Completion additionally requires service by the agents and delivery of their reports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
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


theorem Pass.effects (ok : Pass strict src) :
    ∃ ts p n codes, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Spawned ts p codes ∧ Runs strict p n ∧
      (p.client = .idle → Idle p.checks) ∧
      (∀ m, p.client = .pair m → ∀ cs first, Steps m .empty cs (.done first) →
        Drained m cs first p.checks) := by
  obtain ⟨ts,p,n,lexed,parsed,ran⟩ := ok
  obtain ⟨codes,generated⟩ := consumed parsed
  refine ⟨ts,p,n,codes,lexed,parsed,generated,ran,?_,fun _ mode _ _ => ran.completeTrace mode⟩
  intro solitary
  rw [ran.complete,solitary]
  exact idle

theorem Pass.retry_budget (ok : Pass strict src) :
    ∃ ts p n, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p n ∧
      ∀ m, p.client = .pair m → ∀ i j,
        Drained m (stagger .b i j) .b p.checks ∧
        (∃ t, Actual m 0 fresh (List.replicate i .miss) t ∧ Frame fresh m .empty t) := by
  obtain ⟨ts,p,n,lexed,parsed,ran⟩ := ok
  exact ⟨ts,p,n,lexed,parsed,ran,fun m mode i j =>
    ⟨ran.existsTrace mode i j (.inr rfl),infinite_misses m i⟩⟩

theorem Pass.fifo (ok : Pass strict src) :
    ∃ ts p n codes, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Spawned ts p codes ∧ Runs strict p n ∧
      ∀ m, p.client = .pair m → ∀ cs first, Steps m .empty cs (.done first) →
        Drained m cs first p.checks ∧
        (arrivals cs).Perm [first,first.other] ∧
        (m = .shared → arrivals cs = order cs) ∧
        (∀ v, m = .split v → order cs = [.b,.a]) := by
  obtain ⟨ts,p,n,codes,lexed,parsed,children,ran,_,verified⟩ := ok.effects
  exact ⟨ts,p,n,codes,lexed,parsed,children,ran,
    fun m mode cs first steps => ⟨verified m mode cs first steps,AtomicRetry.fifo steps⟩⟩

end JsProof.Test262.AtomicRetry
