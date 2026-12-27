import Test262ThrowTypeRead
import Test262ThrowTypeRules
import Test262ThrowTypeRestore

/-!
Complete Scripts use the standard single-thrower layout. A separate
diagnostic checks the first failed comparison under a split layout.
Neither unsupported syntax nor an unavailable operation proves a result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

def AllValid (es : List Event) : Prop := ∀ e ∈ es, Event.Valid e

theorem valid_cons {e es} (ok : Event.Valid e) (rest : AllValid es) :
    AllValid (e::es) := by
  intro item member
  cases member with
  | head => exact ok
  | tail _ later => exact rest item later

def Output.Accounted (n : Nat) : Output → Prop
  | .complete es _ => es.length = n ∧ AllValid es
  | .failed es e _ => es.length < n ∧ AllValid es ∧
      ∃ x y, e = .compared x y ∧ x ≠ y

theorem Ran.accounted {s cs out} (ran : Ran s cs out) : out.Accounted cs.length := by
  induction ran with
  | done => exact ⟨rfl,fun _ h => by cases h⟩
  | failed _ diff =>
    exact ⟨Nat.succ_pos _,(fun _ h => by cases h),_,_,rfl,diff⟩
  | @more s c t cs e out _ yes _ ih =>
    cases out with
    | complete es u =>
      exact ⟨congrArg Nat.succ ih.1,valid_cons yes ih.2⟩
    | failed es f u =>
      exact ⟨Nat.succ_lt_succ ih.1,valid_cons yes ih.2.1,ih.2.2⟩

def start (layout : Accessors) (helper strict available : Bool) : State :=
  ⟨initial layout,helper,strict,selectEntry [target thrower available] .undef,[]⟩

theorem registry_admissible (layout : Accessors) (helper strict avail : Bool)
    (xs ys : List Entry) (left : ∀ e ∈ xs, e.name ≠ intrinsicName)
    (right : ∀ e ∈ ys, e.name ≠ intrinsicName) :
    start layout helper strict avail =
      ⟨initial layout,helper,strict,selectEntry (xs ++ target thrower avail :: ys) .undef,[]⟩ := by
  rw [start,registry_projection _ _ _ _ left right]
  have empty : ∀ e ∈ ([] : List Entry), e.name ≠ intrinsicName := fun _ h => by cases h
  have canonical := registry_projection thrower avail [] [] empty empty
  exact congrArg (fun v => State.mk (initial layout) helper strict v []) canonical

def both (test : Bool → Bool) := test false && test true

theorem both_iff {test} : both test = true ↔ ∀ b, test b = true := by
  rw [both,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ bit; cases bit <;> assumption
  · intro ok; exact ⟨ok false,ok true⟩

def Program.check (p : Program) (helper : Bool) :=
  p.commands.any Command.observes && both (fun strict => both fun available =>
    success (p.run (standard thrower) helper strict available))

def Program.diagnostic (p : Program) (helper : Bool) :=
  both fun strict => both fun available =>
    failure (p.run splitLayout helper strict available)

def Program.Success (p : Program) (helper strict : Bool) : Prop :=
  p.commands.any Command.observes = true ∧ ∀ available,
    ∃ es t, Ran (start (standard thrower) helper strict available) p.commands (.complete es t) ∧
      es.length = p.commands.length ∧ AllValid es

def Program.Mismatch (p : Program) (helper strict : Bool) : Prop :=
  ∀ available, ∃ es x y t,
    Ran (start splitLayout helper strict available) p.commands (.failed es (.compared x y) t) ∧
    es.length < p.commands.length ∧ AllValid es ∧ x ≠ y ∧
    ¬ ∃ events final, Ran (start splitLayout helper strict available)
      p.commands (.complete events final)

theorem check_iff {p : Program} {helper} :
    p.check helper = true ↔ ∀ strict, p.Success helper strict := by
  rw [Program.check,Bool.and_eq_true,both_iff]
  constructor
  · rintro ⟨seen,checked⟩ strict
    refine ⟨seen,?_⟩
    intro available
    have good := both_iff.mp (checked strict) available
    cases run : p.run (standard thrower) helper strict available with
    | none => rw [run] at good; cases good
    | some out =>
      cases out with
      | failed => rw [run] at good; cases good
      | complete es t =>
        have tr := execute_iff.mp run
        exact ⟨es,t,tr,tr.accounted⟩
  · intro ok
    refine ⟨(ok false).1,?_⟩
    intro strict
    apply both_iff.mpr
    intro available
    obtain ⟨es,t,done,_⟩ := (ok strict).2 available
    have yes : p.run (standard thrower) helper strict available = some (.complete es t) :=
      execute_iff.mpr done
    rw [yes]; rfl

theorem diagnostic_iff {p : Program} {helper} :
    p.diagnostic helper = true ↔ ∀ strict, p.Mismatch helper strict := by
  rw [Program.diagnostic,both_iff]
  constructor
  · intro checked strict available
    have failed := both_iff.mp (checked strict) available
    cases run : p.run splitLayout helper strict available with
    | none => rw [run] at failed; cases failed
    | some out =>
      cases out with
      | complete => rw [run] at failed; cases failed
      | failed es event t =>
        have tr := execute_iff.mp run
        obtain ⟨early,valid,x,y,rfl,diff⟩ := tr.accounted
        refine ⟨es,x,y,t,tr,early,valid,diff,?_⟩
        rintro ⟨_,_,completed⟩
        cases tr.unique completed
  · intro ok strict
    apply both_iff.mpr
    intro available
    obtain ⟨es,x,y,t,tr,_⟩ := ok strict available
    have yes : p.run splitLayout helper strict available = some (.failed es (.compared x y) t) :=
      execute_iff.mpr tr
    rw [yes]; rfl

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper strict

def SplitFails (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Mismatch helper strict

theorem pass {helper} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok strict⟩

theorem split_fails {helper} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.diagnostic helper = true) (strict : Bool) :
    SplitFails helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,diagnostic_iff.mp ok strict⟩
end JsProof.Test262.ThrowType
