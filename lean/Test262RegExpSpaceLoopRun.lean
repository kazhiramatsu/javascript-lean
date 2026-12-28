import Test262RegExpSpaceLoopBody

/-! The loop terminates for each parsed program. It either reaches
its endpoint after every assertion passed, or reaches the earliest
failed assertion. A failure has no subsequent increment. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open RegExpSweep (Read num)
open TopLevel (Env)
open Values (Number)

def Guard (x : Names) (p : Loop) (u : Nat) (e : Env) (yes : Bool) :=
  Read e (x.key .cursor) (num u) ∧ (Number.ofNat u).lt (.ofNat p.stop) = yes

theorem guard_at (live : At x u e) (ok : Allowed p) (bound : u ≤ p.stop) :
    Guard x p u e (decide (u < p.stop)) := by
  have safe : p.stop ≤ 2^53 := Nat.le_trans ok.bounds.1 (by decide)
  exact ⟨live.cursor.read,Number.natural_lt (Nat.le_trans bound safe) safe⟩

inductive Ran (x : Names) (p : Loop) : Nat → Env → Option Nat → Env → Prop where
  | exit : Guard x p u e false → Ran x p u e none e
  | more : Guard x p u e true → Body x p u e t true → Incremented x u t w →
      Ran x p (u+1) w out z → Ran x p u e out z
  | failed : Guard x p u e true → Body x p u e t false → Ran x p u e (some u) t

def Post (p : Loop) (i : Nat) : Option Nat → Prop
  | none => ∀ j, i ≤ j → CorrectAt p j
  | some j => i ≤ j ∧ Active p j ∧ actual p j ≠ want p j ∧
      ∀ k, i ≤ k → k < j → CorrectAt p k

theorem prior (now : CorrectAt p u) (rest : Post p (u+1) out) : Post p u out := by
  cases out with
  | none =>
    intro k le
    cases Nat.eq_or_lt_of_le le with
    | inl eq => subst k;exact now
    | inr later => exact rest k later
  | some j =>
    obtain ⟨atLeast,inside,bad,earlier⟩ := rest
    refine ⟨Nat.le_of_succ_le atLeast,inside,bad,fun k le low => ?_⟩
    cases Nat.eq_or_lt_of_le le with
    | inl eq => subst k;exact now
    | inr later => exact earlier k later low

theorem completed (live : At x i e) (ok : Allowed p) (remaining : i+n = p.stop) :
    ∃ out t, Ran x p i e out t ∧ Post p i out := by
  induction n generalizing i e with
  | zero =>
    have eq : i = p.stop := remaining
    subst i
    have last := guard_at live ok (Nat.le_refl _)
    rw [decide_eq_false (Nat.lt_irrefl _)] at last
    exact ⟨none,e,.exit last,fun j le inside => False.elim (Nat.not_lt_of_le le inside.1)⟩
  | succ n ih =>
    have inside : i < p.stop := by
      rw [← remaining,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right ..)
    have guard := guard_at live ok (Nat.le_of_lt inside)
    rw [decide_eq_true inside] at guard
    obtain ⟨t,step,ready⟩ := body live ok inside
    cases answer_ : passes p i with
    | false =>
      rw [answer_] at step
      unfold passes at answer_
      split at answer_
      next active =>
        exact ⟨some i,t,.failed guard step,Nat.le_refl _,active,of_decide_eq_false answer_,
          fun _ le low => False.elim (Nat.not_lt_of_le le low)⟩
      next => cases answer_
    | true =>
      rw [answer_] at step
      obtain ⟨w,incr⟩ := increment ready (Nat.lt_of_lt_of_le inside ok.bounds.1)
      have smaller : i+1+n = p.stop := by
        rw [Nat.add_assoc,Nat.add_comm 1];exact remaining
      obtain ⟨out,z,ran,done⟩ := ih incr.ready smaller
      exact ⟨out,z,.more guard step incr ran,prior (passes_iff.mp answer_) done⟩

structure Program where
  names : Names
  loop : Loop
  deriving Lean.ToExpr

def supported (p : Program) := p.names.ready && p.loop.valid
def check (p : Program) := supported p && checkLoop p.loop

def History (p : Program) (out : Option Nat) :=
  Allowed p.loop ∧ Post p.loop 0 out ∧
    ∃ e t, Setup p.names e ∧ Ran p.names p.loop 0 e out t

def Verified (p : Program) := History p none

theorem history {p : Program} (ok : supported p = true) : ∃ out, History p out := by
  obtain ⟨names,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,declared⟩ := setup names
  have allowed := admitted valid
  have current : At p.names 0 e := by
    obtain ⟨_,_,_,_,_,_,atStart⟩ := declared
    exact atStart
  obtain ⟨out,t,run,done⟩ := completed current allowed (Nat.zero_add p.loop.stop)
  exact ⟨out,allowed,done,e,t,declared,run⟩

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨safe,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨out,admissible,done,path⟩ := history safe
  cases out with
  | none => exact ⟨admissible,done,path⟩
  | some j => exact False.elim (done.2.2.1 ((sufficient admissible).mp checked j done.2.1))

theorem refuted (ok : supported p = true) (bad : check p = false) :
    ∃ j, History p (some j) := by
  obtain ⟨out,admissible,done,path⟩ := history ok
  cases out with
  | none =>
    have yes := (sufficient admissible).mpr (fun j => done j (Nat.zero_le _))
    rw [check,yes,ok] at bad
    cases bad
  | some j => exact ⟨j,admissible,done,path⟩

theorem exact_verdict (ok : supported p = true) : check p = true ↔ Verified p := by
  refine ⟨verified,fun done => ?_⟩
  have yes := (sufficient done.1).mpr (fun j => done.2.1 j (Nat.zero_le _))
  rw [check,ok,yes]
  rfl

theorem first_failure {p : Program} (a : History p (some i)) (b : History p (some j)) :
    i = j := by
  obtain ⟨_,⟨_,left,no,priorLeft⟩,_⟩ := a
  obtain ⟨_,⟨_,right,other,priorRight⟩,_⟩ := b
  exact Nat.le_antisymm
    (Nat.not_lt.mp (fun hi => other (priorLeft j (Nat.zero_le _) hi right)))
    (Nat.not_lt.mp (fun hi => no (priorRight i (Nat.zero_le _) hi left)))

end JsProof.Test262.RegExpSpaceLoop
