import Test262ForInScopeOf

/-!
Observation of a completed enumeration includes each source check.
The disjunction case also requires the exact call counts, capturing
the effect of short-circuiting on each retained function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open ForOf.Lexical (Atom Answer State Probe)

inductive Mode where
  | both | eval
  deriving Lean.ToExpr, DecidableEq

inductive Action where
  | members | digits
  | tdz (immutable : Bool) (outer : Atom)
  deriving Lean.ToExpr

def observe : Action → Option (List Answer)
  | .members => members
  | .digits => digits
  | .tdz immutable x => tdz immutable x

inductive Program where
  | probe (form : Form) (checks : List Probe)
  | boundary (outside : Atom)
  | trial (action : Action) (expected : List Answer)
  deriving Lean.ToExpr

def check : Program → Bool
  | .probe form checks => (run form).any (fun s => checks.all (Probe.test s))
  | .boundary outside => decide (pairs outside = some ⟨true,true,true,2,3⟩)
  | .trial a expected => decide (observe a = some expected)

inductive Observed : Program → Prop
  | probe {f checks} {s : State} : run f = some s →
      (∀ q ∈ checks, s.call q.site = some q.expected) → Observed (.probe f checks)
  | boundary {x} : pairs x = some ⟨true,true,true,2,3⟩ → Observed (.boundary x)
  | trial {a expected} : observe a = some expected → Observed (.trial a expected)

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases p with
    | probe f qs =>
      refine .probe (ran f) ?_
      rw [check,ran,Option.any,Values.checked_all] at ok
      intro q h
      exact of_decide_eq_true (ok q h)
    | boundary => exact .boundary (of_decide_eq_true ok)
    | trial => exact .trial (of_decide_eq_true ok)
  · intro obs
    cases obs with
    | probe result ok =>
      rw [check,result,Option.any,Values.checked_all]
      intro q h
      exact decide_eq_true (ok q h)
    | boundary ok => exact decide_eq_true ok
    | trial ok => exact decide_eq_true ok

end JsProof.Test262.ForInScope
