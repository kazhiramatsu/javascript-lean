import DescentCheck
import DescentExamples

set_option backward.match.sparseCases false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace JsProof.Descent.QuadraticTests

open Source Examples

def standard : Quadratic := ⟨1, 1, 0, 2⟩
def wrongConstant : Quadratic := ⟨1, 1, 1, 2⟩
def wrongLinear : Quadratic := ⟨1, -1, 0, 2⟩
def identity : Quadratic := ⟨0, 1, 0, 1⟩

theorem sum_verified : Satisfies sumText nonnegative standard.post := by
  have valid := ((sum_read.proved_iff standard).mp (by rfl)).2
  have total := (sum_read.satisfies_iff _ _).mp valid
  apply (sum_read.satisfies_iff _ _).mpr
  intro x h
  exact total x ((sum_domain x).mpr h)

-- Actual machine observations are tied to the same source. The witness
-- records the unscaled return and both sides of the checked equality.
theorem third_is_first :
    identity.Minimal sum ⟨2, 2, 3, 44, 2, 3⟩ ∧ Executes sumText 2 3 44 ∧
    ¬ Satisfies sumText sum.Reaches identity.post :=
  sum_read.exposes (q := identity) (w := ⟨2, 2, 3, 44, 2, 3⟩) (by rfl)

example : checkQuadratic sumText wrongConstant = .ok (.refuted ⟨0,0,0,8,1,0⟩) := by rfl
example : checkQuadratic sumText wrongLinear = .ok (.refuted ⟨1,1,1,26,0,2⟩) := by rfl
example : checkQuadratic sumText identity = .ok (.refuted ⟨2,2,3,44,2,3⟩) := by rfl

-- Scaling by a negative integer remains exact. No denominator is assumed.
example : checkQuadratic sumText ⟨-3,-3,0,-6⟩ = .ok .proved := by rfl
example : checkQuadratic sumText ⟨0,0,0,0⟩ = .ok .proved := by rfl
example : checkQuadratic sumText ⟨1,-1,0,0⟩ = .ok (.refuted ⟨2,2,3,44,2,0⟩) := by rfl

def strideText : String := include_str "../examples/stride.mjs"
def stride : Scheme := ⟨2, 5, .add, 3, by decide⟩
def strideSpec : Quadratic := ⟨1, 3, 20, 6⟩
def line : Quadratic := ⟨0, 5, 5, 3⟩

theorem stride_read : Corresponds strideText ⟨true, "stride", "x", stride⟩ := by rfl

theorem stride_verified : Satisfies strideText stride.Reaches strideSpec.post :=
  ((stride_read.proved_iff strideSpec).mp (by rfl)).2

theorem stride_inferred : Satisfies strideText stride.Reaches strideSpec.post :=
  stride_read.inferred rfl

theorem stride_refuted :
    line.Minimal stride ⟨2,8,18,44,45,54⟩ ∧ Executes strideText 8 18 44 ∧
    ¬ Satisfies strideText stride.Reaches line.post :=
  stride_read.exposes (q := line) (w := ⟨2,8,18,44,45,54⟩) (by rfl)

-- Only inputs in the termination domain are covered by the equality.
example : Divergent strideText 3 := by
  apply (stride_read.divergent_iff _).mpr
  intro hit
  have bad : (3 : Int) = 2 := (stride.reaches_iff 3).mp hit
  contradiction

-- Non-additive programs never receive a positive or negative outcome
-- from this rule, even on a mathematically tautological equality.
example : checkQuadratic productText ⟨0,0,0,0⟩ = .ok .unsupported := by rfl
example : checkQuadratic differenceText wrongLinear = .ok .unsupported := by rfl

example : checkQuadratic "function f(x){ return x; }" standard =
    .error ⟨"unsupported-descent", "expected a single descending BigInt function", none, none⟩ := by rfl

end JsProof.Descent.QuadraticTests

#print axioms JsProof.Descent.QuadraticTests.sum_verified
#print axioms JsProof.Descent.QuadraticTests.third_is_first
#print axioms JsProof.Descent.QuadraticTests.stride_verified
#print axioms JsProof.Descent.QuadraticTests.stride_inferred
#print axioms JsProof.Descent.QuadraticTests.stride_refuted
