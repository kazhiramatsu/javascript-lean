import Test262BufferViewRead

/-!
The helper must be enabled exactly for callback programs. Paired-mode proofs
use a universal callback theorem rather than reducing the same body 96 times.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferView
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Viewed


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


theorem Runs.uniform {mode p n} (ok : Runs mode p n) (other : Bool) :
    Runs other p n := ⟨ok.helper,ok.last,ok.count⟩

def approved (typed : Bool) (p : Program) := check p && (p.typed == typed)

def Verified (typed strict : Bool) (src : String) :=
  ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p r ∧
    p.typed = typed

theorem verified {raw header body : String} {ts p typed}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved typed p = true) (strict : Bool) :
    Verified typed strict (script strict raw) := by
  obtain ⟨both,enabled⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨last,steps⟩ := (check_iff p).mp both strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,steps,
    beq_iff_eq.mp enabled⟩

theorem Verified.replay {typed strict src}
    (ok : Verified typed strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved typed p = true := by
  obtain ⟨ts,p,r,lexed,parsed,steps,helper⟩ := ok
  refine ⟨ts,p,lexed,parsed,?_⟩
  rw [approved,Bool.and_eq_true,check_iff,beq_iff_eq]
  refine ⟨fun mode => ⟨r,steps.uniform mode⟩,helper⟩

end JsProof.Test262.BufferView
