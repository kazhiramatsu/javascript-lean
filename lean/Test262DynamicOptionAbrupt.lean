import Test262DynamicOptionAbruptRead

/-!
The synchronous assertion family. The async boundary was never reached. Normal Script completion here follows from catching the expected Test262Error or receiving a done generator result with exactly the supplied value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Abrupt
open Interrupt

def Subject.test (p : Subject) : Bool :=
  match p.driver.run {} (.text p.text) with
  | some (.abrupt exit,s) =>
    decide (s.before = p.before) && decide (s.after = p.after) &&
      match exit,p.observed with
      | .error e,none => decide (e = thrown) && sameCtor .test .test
      | .returned value,some expected => decide (value = expected)
      | _,_ => false
  | _ => false

inductive Observed : Exit → Option Nat → Prop where
  | throws : constructor .test = some Category.test.constructorId → Observed (.error thrown) none
  | returns : Observed (.returned n) (some n)

theorem observed {p} (ok : Subject.test p = true) :
    p.before = 1 ∧ p.after = 0 ∧ Observed p.driver.exit p.observed := by
  unfold Subject.test at ok
  rw [effect] at ok
  change (_ && _) = true at ok
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨(of_decide_eq_true ok.1.1).symm,(of_decide_eq_true ok.1.2).symm,?_⟩
  have result := ok.2
  cases branch : p.driver.exit with
  | error e =>
    rw [branch] at result
    cases rhs : p.observed with
    | some => rw [rhs] at result; cases result
    | none =>
      rw [rhs] at result
      change (_ && _) = true at result
      rw [Bool.and_eq_true] at result
      cases of_decide_eq_true result.1
      exact .throws (of_decide_eq_true result.2)
  | returned n =>
    rw [branch] at result
    cases rhs : p.observed with
    | none => rw [rhs] at result; cases result
    | some m =>
      rw [rhs] at result
      have eq : n = m := of_decide_eq_true result
      cases eq
      exact .returns

def check (source : String) := (readSource false source).any Subject.test

structure Completed (strict : Bool) (source : String) (p : Subject) : Prop where
  parsed : readSource strict source = some p
  run : p.driver.run {} (.text p.text) = some (.abrupt p.driver.exit,{before := 1})
  counters : p.before = 1 ∧ p.after = 0
  assertions : Observed p.driver.exit p.observed

def Pass (strict : Bool) (source : String) := ∃ p, Completed strict source p

theorem sound {source} (ok : check source = true) : ∀ strict, Pass strict source := by
  unfold check at ok
  cases step : readSource false source with
  | none => rw [step] at ok; cases ok
  | some p =>
    rw [step] at ok
    obtain ⟨first,second,answer⟩ := observed (p := p) ok
    intro strict
    refine ⟨p,?_,effect _ _ _,⟨first,second⟩,answer⟩
    cases strict with
    | false => exact step
    | true =>
      unfold readSource
      rw [Runtime.tokenize_strict]
      exact step

theorem Completed.no_dispatch {strict source p} (h : Completed strict source p) :
    ∃ r s, p.driver.run {} (.text p.text) = some (r,s) ∧ s.fresh = 0 ∧ s.calls = [] ∧
      s.before = p.before ∧ s.after = p.after :=
  ⟨_,_,h.run,rfl,rfl,h.counters.1.symm,h.counters.2.symm⟩

end JsProof.Test262.DynamicOption.Abrupt
