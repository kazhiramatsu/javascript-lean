import Test262ClassicForUpdateLoop

/-!
Every checked job must finish inside the explicit test budget.
A subsequent loop starts from the actual resulting state. The log
covers the full nonempty run. Unjustified numeric operations fail
the certificate and cannot be observed as a JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForUpdate
open ClassicFor (Action Execution Final Loop skip)
open ForOf (Exit Scalar)
open JsProof.Values (Datum Number)

def num (n : Nat) : Datum := .number (.ofNat n)

inductive Goal where
  | clear
  | index (i : Nat)
  | both (i j : Nat)
  | same (j : Nat)
  deriving Lean.ToExpr

def Goal.test (s : Frame) : Goal → Bool
  | .clear => true
  | .index n => Harness.strict (num s.i) (num n)
  | .both n m => Harness.strict (num s.i) (num n) && Harness.strict (num s.j) (num m)
  | .same m => Harness.accepts (some true) (num s.j) (num m)

def Goal.Holds (s : Frame) : Goal → Prop
  | .clear => True
  | .index n => Harness.strict (num s.i) (num n) = true
  | .both n m =>
    Harness.strict (num s.i) (num n) = true ∧ Harness.strict (num s.j) (num m) = true
  | .same m => Harness.Returns (some true) (num s.j) (num m)

theorem goal_iff {s g} : Goal.test s g = true ↔ Goal.Holds s g := by
  cases g with
  | clear => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | index => exact Iff.rfl
  | both => rw [Goal.test,Goal.Holds,Bool.and_eq_true]
  | same => rw [Goal.test,Goal.Holds,Harness.accepts_iff]

structure Job where
  cycle : Cycle
  goal : Goal
  deriving Lean.ToExpr

def normal (e : Exit) : Bool :=
  match e.finish with
  | .normal _ => true
  | _ => false

theorem normal_iff {e} : normal e = true ↔ ∃ v, e.finish = .normal v := by
  unfold normal
  cases e.finish with
  | normal v => exact ⟨fun _ => ⟨v,rfl⟩,fun _ => rfl⟩
  | stop | next | leave | raised => exact ⟨fun no => (nomatch no),fun ⟨_,eq⟩ => nomatch eq⟩

def accepted (g : Goal) (r : Final Frame) :=
  normal r.exit && fits r.state.i && fits r.state.j && r.state.events.all Event.allowed &&
    g.test r.state

def Agreed (g : Goal) (r : Final Frame) : Prop :=
  (∃ v, r.exit.finish = .normal v) ∧ fits r.state.i = true ∧ fits r.state.j = true ∧
  r.state.events.all Event.allowed = true ∧ g.Holds r.state

theorem accepted_iff {g r} : accepted g r = true ↔ Agreed g r := by
  rw [accepted,Agreed,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    normal_iff,goal_iff]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

def budget : Nat := 32

def job (j : Job) (s : Frame) : Option Frame :=
  match ClassicFor.run j.cycle.loop [] budget s with
  | some r => if accepted j.goal r then some r.state else none
  | none => none

def Finished (j : Job) (s t : Frame) :=
  ∃ n r, n ≤ budget ∧ Execution j.cycle.loop [] n s r ∧
    Agreed j.goal r ∧ r.state = t

theorem job_iff {j s t} : job j s = some t ↔ Finished j s t := by
  constructor
  · intro eq
    unfold job at eq
    cases ran : ClassicFor.run j.cycle.loop [] budget s with
    | none => rw [ran] at eq;cases eq
    | some r =>
      rw [ran] at eq
      dsimp only at eq
      cases done : accepted j.goal r with
      | false => rw [done] at eq;cases eq
      | true =>
        rw [done] at eq
        cases eq
        obtain ⟨n,ok,x⟩ := ClassicFor.run_iff.mp ran
        exact ⟨n,_,ok,x,accepted_iff.mp done,rfl⟩
  · rintro ⟨n,r,ok,x,a,rfl⟩
    have hit := (x.exact budget).1.mpr ok
    simp only [job,hit,accepted_iff.mpr a,↓reduceIte]

theorem Finished.exact {j s t} (h : Finished j s t) :
    Exact t.i ∧ Exact t.j ∧ (∀ e ∈ t.events, Sound e) ∧ j.goal.Holds t := by
  obtain ⟨_,_,_,_,⟨_,i,k,ev,ok⟩,rfl⟩ := h
  exact ⟨accurate i,accurate k,history ev,ok⟩

inductive Series : List Job → Frame → Frame → Prop
  | empty : Series [] s s
  | next : Finished j s u → Series more u t → Series (j::more) s t

def run : List Job → Frame → Option Frame
  | [],s => some s
  | j::more,s => do run more (← job j s)

theorem run_iff {jobs s t} : run jobs s = some t ↔ Series jobs s t := by
  induction jobs generalizing s with
  | nil => exact ⟨fun h => by cases h;exact .empty,fun h => by cases h;rfl⟩
  | cons j jobs ih =>
    constructor
    · intro eq
      rw [run] at eq
      cases first : job j s with
      | none => rw [first] at eq;cases eq
      | some u =>
        rw [first] at eq
        exact .next (job_iff.mp first) (ih.mp eq)
    · intro h
      cases h with
      | next a b =>
        rw [run,job_iff.mpr a]
        exact ih.mpr b

theorem Series.exact {j jobs s t} (ran : Series (j :: jobs) s t) :
    Exact t.i ∧ Exact t.j ∧ ∀ e ∈ t.events, Sound e := by
  induction jobs generalizing j s with
  | nil =>
    cases ran with
    | next done finish =>
      cases finish
      exact ⟨done.exact.1,done.exact.2.1,done.exact.2.2.1⟩
  | cons _ _ ih =>
    cases ran with
    | next _ more => exact ih more

end JsProof.Test262.ClassicForUpdate
