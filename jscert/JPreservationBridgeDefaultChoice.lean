import JPreservationBridgeDefaultSearch

/-!
The modern selector chooses the full suffix beginning at the first
matching key, or at default on a miss. The agreement and difference
lemmas compare both rules on a single ordered case list.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Cases
open Switch.Defaults

def modern (v : Selector) (d : Segment) (tail : Rows) : Rows → Path
  | [] => match pick v tail with
          | [] => marked d tail
          | y :: ys => trail (y :: ys)
  | x :: xs => trail (x :: xs) ++ marked d tail

open JsProof.Test262.Completions.Flow (chooseCases fromKey)

theorem pick_after (v : Selector) (tail : Rows) :
    fromKey (some v.value) (clauses (trail tail)) = clauses (trail (pick v tail)) := by
  induction tail with
  | nil => rfl
  | cons x xs ih =>
    change fromKey _ ((some x.key.value,_) :: clauses (trail xs)) = _
    rw [fromKey,pick]
    by_cases eq : x.key.value = v.value
    · rw [ite_eq_left (congrArg some eq),ite_eq_left eq]
      rfl
    · rw [ite_eq_right (fun h => eq (Option.some.inj h)),ite_eq_right eq]
      exact ih

theorem choice (v : Selector) (xs : Rows) (d : Segment) (tail : Rows) :
    chooseCases v.value (clauses (trail xs ++ marked d tail)) =
      clauses (modern v d tail (pick v xs)) := by
  induction xs with
  | nil =>
    change chooseCases _ ((none,Statement.block d.items) :: clauses (trail tail)) =
      clauses (modern v d tail [])
    rw [chooseCases,fromKey,ite_eq_right (by simp),pick_after,
      fromKey,ite_eq_left rfl,modern]
    cases pick v tail <;> rfl
  | cons x xs ih =>
    change chooseCases _ ((some x.key.value,_) :: clauses (trail xs ++ marked d tail)) = _
    rw [chooseCases,fromKey,pick]
    by_cases eq : x.key.value = v.value
    · rw [ite_eq_left (congrArg some eq),ite_eq_left eq]
      rfl
    · rw [ite_eq_right (fun h => eq (Option.some.inj h)),ite_eq_right eq,fromKey,ite_eq_right (by simp)]
      exact ih

theorem selected_append (a b : Path) :
    selected (a ++ b) = (selected a).next (selected b) := by
  induction a with
  | nil => exact (Mark.left _).symm
  | cons x xs ih => rw [List.cons_append,selected,selected,ih,Mark.assoc]

theorem miss_both (v : Selector) (xs : Rows) (d : Segment) (tail : Rows)
    (first : pick v xs = []) (second : pick v tail = []) :
    legacy v d tail (pick v xs) = d.mark ∧
    selected (modern v d tail (pick v xs)) = d.mark.next (selected (trail tail)) := by
  rw [first,legacy,modern,second]
  exact ⟨Mark.right d.mark,rfl⟩

theorem later_hit (v : Selector) (xs : Rows) (d : Segment) (tail : Rows)
    (first : pick v xs = []) (second : pick v tail ≠ []) :
    legacy v d tail (pick v xs) = selected (modern v d tail (pick v xs)) := by
  rw [first,legacy,modern]
  cases h : pick v tail with
  | nil => exact False.elim (second h)
  | cons => rfl

theorem before_hit (v : Selector) (xs : Rows) (d : Segment) (tail : Rows)
    (first : pick v xs ≠ []) :
    legacy v d tail (pick v xs) = through (selected (trail (pick v xs))) d tail ∧
    selected (modern v d tail (pick v xs)) =
      (selected (trail (pick v xs))).next (selected (marked d tail)) := by
  cases h : pick v xs with
  | nil => exact False.elim (first h)
  | cons => exact ⟨rfl,selected_append _ _⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
