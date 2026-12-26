import DescentSource
import DescentSum

/-!
Embedding these three fixture files as concrete strings binds each theorem
to all of its bytes. Changing a recursive operand, binding or stride changes
the input to the kernel's correspondence check.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace JsProof.Descent.Examples

open Source

def sumText : String := include_str "../examples/sum.mjs"
def productText : String := include_str "../examples/product.mjs"
def differenceText : String := include_str "../examples/difference.mjs"

def sumDecl : Declaration := ⟨false, "f", "n", sum⟩
def product : Scheme := ⟨1, 1, .mul, 2, by decide⟩
def difference : Scheme := ⟨2, 5, .sub, 3, by decide⟩

theorem sum_read : Corresponds sumText sumDecl := by rfl

theorem product_read :
    Corresponds productText ⟨true, "product", "n", product⟩ := by rfl

theorem difference_read :
    Corresponds differenceText ⟨true, "difference", "x", difference⟩ := by rfl

theorem correct : Satisfies sumText nonnegative sumPost :=
  (sum_read.satisfies_iff _ _).mpr sum_correct

theorem exact_sum (x y : Int) (steps : Nat) :
    Executes sumText x y steps ↔ 0 ≤ x ∧ y = answer x ∧ steps = 18*x.toNat + 8 :=
  (sum_read.executes_iff x y steps).trans
    (((sum.exec_iff x y steps).symm).trans (sum_exec_iff x y steps))

theorem negative (x : Int) (lt : x < 0) : Divergent sumText x :=
  ⟨sumDecl, sum_read, sum_diverges lt⟩

theorem wrong : Executes sumText 1 1 26 ∧ ¬ Satisfies sumText nonnegative offByOne :=
  sum_read.refuted wrong_formula

theorem product_at_nine : Executes productText 9 945 80 :=
  (product_read.executes_iff _ _ _).mpr ⟨rfl, rfl, rfl⟩

theorem skips_base : Divergent productText 4 := by
  apply (product_read.divergent_iff _).mpr
  intro hit
  have bad : (4 : Int) = 3 := (product.reaches_iff 4).mp hit
  contradiction

theorem difference_at_eight : Executes differenceText 8 8 44 :=
  (difference_read.executes_iff _ _ _).mpr ⟨rfl, rfl, rfl⟩

-- The compiled machine can use any fuel. Cost and return are checked
-- separately from the arithmetic contract.
example : run sum.body 61 (start sum.body 3) = .exhausted := by rfl
example : run sum.body 62 (start sum.body 3) = .done (.big 6) := by rfl
example : run sum.body 90 (start sum.body 3) = .done (.big 6) := by rfl
example : run sum.body 90 (start sum.body (-1)) = .exhausted := by rfl

end JsProof.Descent.Examples
