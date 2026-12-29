import Test262AtomicCellRead
import Test262AtomicCellLaws

/-!
Every admitted file has a nonempty list of successful comparisons realized in byte memory for both byte orders and every selected constructor and factory. The ES2025 host supplies the pinned factories. Execution is restricted to an isolated block owned by a single agent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)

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


def checkAs (shared : Bool) (p : Program) : Bool :=
  decide (p.source.sharedStorage = shared) && check p

def PassAs (shared strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧
    p.source.sharedStorage = shared ∧ Runs strict p last

theorem pass_as {raw header body : String} {ts p shared}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkAs shared p = true) (strict : Bool) : PassAs shared strict (script strict raw) := by
  obtain ⟨storage,checked⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨last,run⟩ := (check_iff p).mp checked strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,of_decide_eq_true storage,run⟩

theorem PassAs.script (ok : PassAs h strict src) : Pass strict src := by
  obtain ⟨ts,p,last,tokens,parsed,_,run⟩ := ok
  exact ⟨ts,p,last,tokens,parsed,run⟩

theorem PassAs.observes {shared : Bool} (ok : PassAs shared strict src) :
    ∃ ts p n, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      p.source.sharedStorage = shared ∧ Runs strict p n ∧ 0 < n ∧ n = p.probes ∧
      ∀ e ∈ p.source.lanes, ∀ maker ∈ p.source.factories, ∀ little,
        ∃ log, Witnessed p e maker little zeros log ∧
          (events shared (format e) (span e little) log.records).length =
            (if shared then p.code.length else 0) ∧
          (∀ r ∈ log.records, r.call.check.Observed ((format e).box r.reply.result)) ∧
          (∀ b, (span e little).Apart b →
            b.read (commit (span e little) log.records zeros) = b.read zeros) := by
  obtain ⟨ts,p,n,tokens,parsed,storage,ran⟩ := ok
  subst shared
  refine ⟨ts,p,n,tokens,consumed parsed,rfl,ran,?_,ran.probes,?_⟩
  · rw [ran.probes]; exact ran.positive
  · intro e mem maker selected little
    obtain ⟨log,sound⟩ := ran.start mem selected little
    exact ⟨log,sound,sound.event_count,
      fun _ member => (sound.observed member).2,fun _ away => sound.framed away⟩

end JsProof.Test262.AtomicCell
