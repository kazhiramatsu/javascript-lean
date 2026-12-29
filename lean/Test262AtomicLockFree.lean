import Test262AtomicLockFreeRead

/-!
Observation for every legal agent field assignment. The corners profile even admits an eight-byte field that varies across calls. Stable profiles use the 17th-edition field stability rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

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


def checkAs (profile : Profile) (p : Program) : Bool :=
  decide (p.profile = profile) && check p

def PassAs (profile : Profile) (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧
    p.profile = profile ∧ Runs strict p last

theorem pass_as {raw header body : String} {ts p profile}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkAs profile p = true) (strict : Bool) : PassAs profile strict (script strict raw) := by
  obtain ⟨same,checked⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨last,run⟩ := (check_iff p).mp checked strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,of_decide_eq_true same,run⟩

theorem PassAs.observes (ok : PassAs profile strict src) :
    ∃ ts p log t, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      p.profile = profile ∧ ∀ a, Checked a p log t := by
  obtain ⟨ts,p,_,tokens,parsed,same,log,t,_,all⟩ := ok
  exact ⟨ts,p,log,t,tokens,consumed parsed,same,all⟩

def Answer.witness : Answer → Answer → Agent
  | .fixed b,_ | _,.fixed b => fun _ => !b
  | .field i,.field _ => fun j => decide (j = i)

theorem Answer.different {x y : Answer} (ne : x ≠ y) :
    x.atAgent (Answer.witness x y) ≠ y.atAgent (Answer.witness x y) := by
  cases x with
  | fixed b =>
    cases y with
    | fixed => exact fun eq => ne (congrArg Answer.fixed eq)
    | field => cases b <;> intro eq <;> cases eq
  | field i =>
    cases y with
    | fixed b => cases b <;> intro eq <;> cases eq
    | field j =>
      intro eq
      have hit : decide (i=i) = decide (j=i) := eq
      exact ne (congrArg Answer.field (of_decide_eq_true (hit.symm.trans (decide_eq_true rfl))).symm)

theorem Comparison.mismatch {c : Comparison} (bad : c.equal = false) :
    ∃ a, ¬ c.holds a := by
  have ne : c.left ≠ c.right := by
    intro same
    have yes : c.equal = true := decide_eq_true same
    rw [yes] at bad
    cases bad
  cases c with
  | mk l r msg =>
    cases l with
    | answer x =>
      cases r with
      | answer y =>
        exact ⟨x.witness y,fun eq => Answer.different (fun h => ne (congrArg _ h))
          (Values.Datum.flag.inj eq)⟩
      | text => exact ⟨fun _ => true, by intro eq; cases eq⟩
    | text =>
      cases r with
      | answer => exact ⟨fun _ => true, by intro eq; cases eq⟩
      | text =>
        exact ⟨fun _ => true,fun eq => ne (congrArg Symbolic.text (Values.Datum.text.inj eq))⟩

end JsProof.Test262.AtomicLockFree
