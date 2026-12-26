import DescentM1
import DescentExamples

set_option backward.match.sparseCases false

namespace JsProof.Descent.Examples

/-- A user postcondition proved by the general rule, without evaluating
    the product or computing a recursion bound. -/
theorem product_positive :
    Source.Satisfies productText product.Reaches (fun _ y => 0 < y) := by
  apply (product_read.satisfies_iff _ _).mpr
  apply product.certify
  · exact (by decide : (0 : Int) < 1)
  · intro x reaches _ v positive
    obtain ⟨k, rfl⟩ := reaches
    exact Int.mul_pos (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1)
      (product.input_ge k)) positive

theorem one_is_first_failure :
    Source.Executes sumText 1 1 26 ∧ ¬ offByOne 1 1 ∧
      ∀ x : Nat, x < 1 → offByOne x (answer x) := by
  refine ⟨wrong.1, wrong_formula.violated, ?_⟩
  intro x lt
  have eq := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ lt)
  subst x
  rfl

def target (pre : JsProof.Formula) (post : JsProof.Post) : M1.Target :=
  ⟨sumDecl, pre, post⟩

/-- Contract metadata is irrelevant to the machine transitions. An
    available M1 history, including recursive invocations, is retained. -/
theorem sum_replay (pre : JsProof.Formula) (post : JsProof.Post)
    {x : Int} (ok : 0 ≤ x) :
    ∃ trace, JsProof.Exec (target pre post).program ((target pre post).initial x)
      (.ret (.big (answer x))) trace ∧
      ∀ fuel, JsProof.run (target pre post).program fuel ((target pre post).initial x) =
        if cost x.toNat ≤ fuel then .done (.ret (.big (answer x))) trace else .exhausted :=
  M1.source_budget (t := target pre post) sum_read ⟨sumDecl, sum_read, sum_exec ok⟩

theorem negative_replay (pre : JsProof.Formula) (post : JsProof.Post)
    {x : Int} (lt : x < 0) (fuel : Nat) :
    JsProof.run (target pre post).program fuel ((target pre post).initial x) = .exhausted :=
  (M1.source_divergent_iff (t := target pre post) sum_read x).mp (negative x lt) fuel

end JsProof.Descent.Examples

#print axioms JsProof.Descent.Examples.product_positive
#print axioms JsProof.Descent.Examples.one_is_first_failure
#print axioms JsProof.Descent.Examples.sum_replay
#print axioms JsProof.Descent.Examples.negative_replay
