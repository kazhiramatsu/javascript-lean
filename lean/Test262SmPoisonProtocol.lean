import Test262SmShellRead

/-!
The poison is an object, so a new error with the same name or message cannot satisfy the assertion. A throw getter or throw invocation never appears in the exact successful prefix. size and resultValue are inert data because each experiment stops before its normal range step or value observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPoison
open Objects YieldDelegate
open Values (Text)

inductive Poison where
  | next | value | done
  deriving Lean.ToExpr

/-- Symbolic identities 0..4 belong to the inner generator, its iterator
  method, next, result and throw. The Error identity is distinct. -/
def hook (site : Poison) (token : Nat) : Host Nat
  | n,.get 0 .iterator => some (.ok (.object 1),n)
  | n,.call .iterator 0 (.object 1) [] => some (.ok (.object 0),n)
  | n,.get 0 .next =>
    match site with
    | .next => some (.error (.user (.object (token+5))),n)
    | _ => some (.ok (.object 2),n)
  | n,.call (.method .next) 0 (.object 2) [.primitive .undef] => some (.ok (.object 3),n)
  | n,.get 3 .done =>
    match site with
    | .done => some (.error (.user (.object (token+5))),n)
    | .value => some (.ok (.primitive (.flag true)),n)
    | .next => none
  | n,.get 3 .value =>
    match site with
    | .value => some (.error (.user (.object (token+5))),n)
    | _ => none
  | n,.get 0 .raise => some (.ok (.object 4),n)
  | n,.call (.method .raise) 0 (.object 4) [_] =>
    some (.error (.user .undef),n+1)
  | _,_ => none

def thrown (token : Nat) : Response := .error (.user (.object (token+5)))

def trail (site : Poison) (token : Nat) : List Event :=
  let head : List Event := [⟨.get 0 .iterator,.ok (.object 1)⟩,
    ⟨.call .iterator 0 (.object 1) [],.ok (.object 0)⟩]
  let called : List Event := [⟨.get 0 .next,.ok (.object 2)⟩,
    ⟨.call (.method .next) 0 (.object 2) [.undef],.ok (.object 3)⟩]
  head ++ match site with
    | .next => [⟨.get 0 .next,thrown token⟩]
    | .done => called ++ [⟨.get 3 .done,thrown token⟩]
    | .value => called ++ [⟨.get 3 .done,.ok (.primitive (.flag true))⟩,
        ⟨.get 3 .value,thrown token⟩]

def receipt (site : Poison) (token before : Nat) : Receipt Nat :=
  ⟨.abrupt (.user (.object (token+5))),before,trail site token⟩

theorem failed (site : Poison) (token before : Nat) :
    Trace (hook site token) before (.method 0) (receipt site token before) := by
  apply transact_iff.mp
  cases site <;> rfl

theorem unchanged {site : Poison} {token before r}
    (ran : Trace (hook site token) before (.method 0) r) :
    r.outcome = .abrupt (.user (.object (token+5))) ∧
    r.state = before ∧ r.events = trail site token := by
  rw [ran.unique (failed site token before)]
  exact ⟨rfl,rfl,rfl⟩

theorem would_log (site : Poison) (token before : Nat) (sent : V) :
    hook site token before (.call (.method .raise) 0 (.object 4) [sent]) =
      some (.error (.user .undef),before+1) := rfl

structure Probe where
  size : Nat
  poison : Poison
  resultValue : Option Nat
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Probe

def approved (p : Program) := p.all fun probe => probe.expected.isEmpty

inductive Performed (token : Nat) : Nat → Program → Prop where
  | nil : Performed token before []
  | next {x : Probe} (ran : Trace (hook x.poison token) before (.method 0) r)
      (same : r.outcome = .abrupt (.user (.object (token+5))))
      (checked : List.replicate r.state 120 = x.expected)
      (rest : Performed token r.state xs) : Performed token before (x::xs)

def Runs (p : Program) := ∀ token, Performed token 0 p

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok token
    induction p with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨empty,more⟩ := Bool.and_eq_true_iff.mp ok
      have eq : x.expected = [] := List.isEmpty_iff.mp empty
      exact .next (failed x.poison token 0) rfl eq.symm (ih more)
  · intro all
    have aux : ∀ xs, Performed 0 0 xs → approved xs = true := by
      intro xs
      induction xs with
      | nil => intro; rfl
      | cons x xs ih =>
        intro ok
        cases ok with
        | next ran _ checked rest =>
          have eq := (unchanged ran).2.1
          rw [eq] at checked rest
          apply Bool.and_eq_true_iff.mpr
          exact ⟨List.isEmpty_iff.mpr checked.symm,ih rest⟩
    exact aux p (all 0)

end JsProof.Test262.SmPoison
