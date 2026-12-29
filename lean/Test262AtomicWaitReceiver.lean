import Test262AtomicWaitReceiverRead

/-!
Disjoint helper profiles. The source binds the host transfer count and the individual receiver checks, independent of arbitrary subsequent operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitReceiver
open Objects.TypedArrays (Element Fixed Witness Capacity)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)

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

def checkAs (detach : Bool) (p : Program) : Bool :=
  decide (p.context.detached = detach) && check p

def PassAs (detach strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧
    p.context.detached = detach ∧ Runs strict p last

theorem pass_as {raw header body : String} {ts p detach}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkAs detach p = true) (strict : Bool) : PassAs detach strict (script strict raw) := by
  obtain ⟨same,checked⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨last,run⟩ := (check_iff p).mp checked strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,of_decide_eq_true same,run⟩

theorem PassAs.observes (ok : PassAs detach strict src) :
    ∃ ts p last, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      p.context.detached = detach ∧ Runs strict p last ∧ last = p.count true ∧
      (detach = true → ∃ id a, p.context.setup = .view id a ∧ Transfer a) ∧
      ∀ (S A : Type) (half : Bool) (request : Probe → Request S)
        (resume : Probe → Location → S → Except Fault A × S) (s : S),
        visit p.context request resume (p.active half) s = some s := by
  obtain ⟨ts,p,last,tokens,parsed,same,ran⟩ := ok
  exact ⟨ts,p,last,tokens,consumed parsed,same,ran,ran.count,fun yes => ran.transfer (same.trans yes),
    fun _ _ half req resume s => ran.ordered half req resume s⟩

end JsProof.Test262.AtomicWaitReceiver
