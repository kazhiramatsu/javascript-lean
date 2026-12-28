import Test262ClassicForProgress
import Test262ClassicForUpdateExact

/-!
Omitted test and update in a for loop. The countdown tracks the exact carried value and state, including the last break. The second rule set models the historical ES5 branch completion for comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForEmpty
open ClassicFor (Execution Countdown Final Loop always skip)
open ForOf (Exit Scalar)

inductive Rules where
  | es5 | edition16
  deriving DecidableEq, Lean.ToExpr

/-- A postfix increment yields the previous counter value. -/
def previous : Nat → Scalar
  | 0 => .undef
  | k+1 => .num k

/-- UpdateEmpty on the selected arm precedes ForBodyEvaluation in ES2025. -/
def selected (rules : Rules) (e : Exit) : Exit :=
  match rules with
  | .es5 => e
  | .edition16 => e.fill (some .undef)

def body (rules : Rules) (limit k : Nat) : Exit × Nat :=
  if k = limit then (selected rules (.stop none none),k)
  else (selected rules (.normal (some (.num k))),k+1)

def loop (rules : Rules) (limit : Nat) : Loop Nat :=
  ⟨fun _ => (.ok (),0),skip,always,body rules limit,skip⟩

def returned (rules : Rules) (limit : Nat) : Scalar :=
  match rules with
  | .es5 => previous limit
  | .edition16 => .undef

def last (rules : Rules) (limit : Nat) : Final Nat :=
  ⟨.body,.stop none (some (returned rules limit)),limit⟩

def remaining (limit n : Nat) (v : Scalar) (k : Nat) : Prop :=
  v = previous k ∧ k + n = limit

theorem count_up (rules : Rules) (limit : Nat) :
    Countdown (loop rules limit) [] (remaining limit) (last rules limit) := by
  constructor
  · rintro v k ⟨rfl,eq⟩
    change k = limit at eq
    subst k
    have stop : body rules limit limit = (selected rules (.stop none none),limit) :=
      ite_eq_left (Eq.refl limit)
    cases rules with
    | es5 => exact .stop (e := .stop none none) rfl rfl stop rfl
    | edition16 => exact .stop (e := .stop none (some .undef)) rfl rfl stop rfl
  · rintro n v k ⟨rfl,eq⟩
    have next : k+1+n = limit := by rw [Nat.succ_add];exact eq
    have lt : k < limit := next ▸ Nat.le_add_right (k+1) n
    have step : body rules limit k = (.normal (some (.num k)),k+1) := by
      rw [body,ite_eq_right (Nat.ne_of_lt lt)]
      cases rules <;> rfl
    exact ⟨.num k,_,.loop (e := .normal (some (.num k))) rfl rfl step rfl rfl rfl,rfl,next⟩

theorem execution (rules : Rules) (limit initial : Nat) :
    Execution (loop rules limit) [] (limit+1) initial (last rules limit) :=
  (count_up rules limit).cost (.ready rfl rfl) ⟨rfl,Nat.zero_add _⟩

theorem finish (rules : Rules) (limit : Nat) :
    (last rules limit).exit.finish = .normal (some (returned rules limit)) := rfl

theorem change_of_rules (n : Nat) :
    (last .es5 (n+1)).exit.finish = .normal (some (.num n)) ∧
    (last .edition16 (n+1)).exit.finish = .normal (some .undef) ∧
    (last .es5 (n+1)).state = (last .edition16 (n+1)).state := ⟨rfl,rfl,rfl⟩

theorem increment_exact {limit k : Nat} (small : limit ≤ 1000) (more : k < limit) :
    ClassicForUpdate.Exact k ∧ ClassicForUpdate.Exact (k+1) := by
  have endFits : limit ≤ 2^53 := Nat.le_trans small (by decide)
  exact ⟨Values.Number.natural_exact (Nat.le_trans (Nat.le_of_lt more) endFits),
    Values.Number.natural_exact (Nat.le_trans more endFits)⟩

end JsProof.Test262.ClassicForEmpty
