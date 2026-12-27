import Test262StringIndexLoopStep

/-! A successful complete loop is equivalent to one closed-form check.
The universal proof still executes the conversion and search at every
iteration. Both postfix increments are exact binary64 additions. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIndexLoop
open Objects
open Values (Number)

inductive Iterations (p : Program) : Nat → Prop where
  | done : (Number.ofNat (p.low+k)).lt (.ofNat p.high) = false → Iterations p k
  | next : (Number.ofNat (p.low+k)).lt (.ofNat p.high) = true →
      Observed p k → Strings.Series.Sum (p.low+k) 1 → Strings.Series.Sum k 1 →
      Iterations p (k+1) → Iterations p k

variable {p : Program} {k : Nat}

theorem iterations (ok : Valid p) (eq : p.start.misses = p.miss)
    (remaining : Nat) (offset : k+remaining = p.count) : Iterations p k := by
  induction remaining generalizing k with
  | zero =>
    have endAt : k = p.count := offset
    rw [endAt]
    apply Iterations.done
    rw [ok.guard (Nat.le_refl _),decide_eq_false (Nat.lt_irrefl _)]
  | succ n ih =>
    have inside : k < p.count := by
      rw [← offset]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
    have upper : p.low+k+1 ≤ 65536 := by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left inside p.low)
        (Nat.le_trans (Nat.le_of_eq ok.finish) ok.high)
    refine .next ?_ ((observe_iff ok inside).mpr eq) (Strings.Series.addition upper)
      (Strings.Series.addition ?_) (ih ?_)
    · rw [ok.guard (Nat.le_of_lt inside),decide_eq_true inside]
    · rw [Nat.add_assoc] at upper
      exact Nat.le_trans (Nat.le_add_left ..) upper
    · rw [Nat.add_right_comm k 1 n]
      exact offset

theorem Iterations.atIndex (steps : Iterations p k) (ok : Valid p)
    (lo : k ≤ j) (inside : j < p.count) : Observed p j := by
  induction steps with
  | done stop =>
    have lt := Nat.lt_of_le_of_lt lo inside
    rw [ok.guard (Nat.le_of_lt lt),decide_eq_true lt] at stop
    cases stop
  | next _ seen _ _ _ ih =>
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => cases eq;exact seen
    | inr lt => exact ih lt

def check (p : Program) := decide (Valid p) && decide (p.start.misses = p.miss)

def Verified (p : Program) :=
  Valid p ∧ Listed ∧ Created p.subject ∧ Installed p.subject ∧ Iterations p 0

theorem check_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,eq⟩
    exact ⟨ok,listed,created ok.subject,installed _,iterations ok eq p.count (Nat.zero_add _)⟩
  · rintro ⟨ok,_,_,_,ran⟩
    have first : 0 < p.count := Nat.sub_pos_of_lt ok.2.2.1
    exact ⟨ok,(observe_iff ok first).mp (ran.atIndex ok (Nat.zero_le _) first)⟩

theorem verified {p : Program} (ok : check p = true) : Verified p := check_iff.mp ok

theorem first_failure (ok : Valid p) (bad : check p = false) :
    (Number.ofNat p.low).lt (.ofNat p.high) = true ∧ ¬ Observed p 0 := by
  have first : 0 < p.count := Nat.sub_pos_of_lt ok.2.2.1
  refine ⟨(ok.guard (Nat.zero_le _)).trans (decide_eq_true first),?_⟩
  intro observed
  have eq := (observe_iff ok first).mp observed
  rw [check,decide_eq_true ok,decide_eq_true eq] at bad
  cases bad

end JsProof.Test262.StringIndexLoop
