import Test262ClassicForCountPrecision
import Test262ClassicForCountDestructure

/-!
Recover execution, arithmetic and access postconditions directly from the parsed loop and its assertion. The checker uses the recurrence for the sum. The proof also derives the corresponding arithmetic-series equation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCount
open ForOf.Lexical (Answer num)
open ClassicForUpdate (Exact)
open ClassicFor (Execution)

inductive Program where
  | count (fixed : Bool) (x z n expected : Nat)
  | pattern (v : Nat) (wants : List Answer)
  deriving Lean.ToExpr

def check : Program → Bool
  | .count _ x z n expected =>
    decide (x ≤ 1000) && decide (z+n ≤ 1000) &&
      decide (total x z n = expected)
  | .pattern v wants => decide (v ≤ 1000) && decide (observed v = wants)

structure Summed (fixed : Bool) (x z n expected : Nat) : Prop where
  operand : x ≤ 1000
  limit : z+n ≤ 1000
  ran : Execution (loop x (z+n)) [] (n+1) (start fixed x z) (result fixed x z n)
  arithmetic : ∀ k, k ≤ n →
    Exact x ∧ Exact (z+k) ∧ Exact (x+(z+k)) ∧ Exact (total x z k)
  cells : ∀ k,
    let c := current fixed x k
    c.capture.invoke c.memory = some (.normal (num x)) ∧
      c.address = some (.iteration (if fixed then 0 else k+1))
  answer : (result fixed x z n).state.sum = expected
  formula : expected + expected + n = n * ((x+z)+(x+z)+n)
  finalIndex : (result fixed x z n).state.index = z+n

inductive Observed : Program → Prop
  | count : Summed fixed x z n expected → Observed (.count fixed x z n expected)
  | pattern : v ≤ 1000 → Exact v → Bound v → observed v = wants → Observed (.pattern v wants)

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | count fixed x z n expected =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨small,limit⟩,value⟩
      have a := of_decide_eq_true small
      have b := of_decide_eq_true limit
      cases of_decide_eq_true value
      exact .count ⟨a,b,execution _ _ _ _,precise a b,read_at _ _,rfl,sum_formula _ _ _,rfl⟩
    · intro ok
      cases ok with
      | count h => exact ⟨⟨decide_eq_true h.operand,decide_eq_true h.limit⟩,decide_eq_true h.answer⟩
  | pattern v wants =>
    rw [check,Bool.and_eq_true]
    constructor
    · rintro ⟨small,matchOutput⟩
      have a := of_decide_eq_true small
      exact .pattern a (Values.Number.natural_exact (Nat.le_trans a (by decide)))
        (bound_one _) (of_decide_eq_true matchOutput)
    · intro ok
      cases ok with
      | pattern h _ _ output => exact ⟨decide_eq_true h,decide_eq_true output⟩

end JsProof.Test262.ClassicForCount
