import Test262FunctionCallVectorsArrays

/-! The scalar count check precedes any loop of same-value comparisons. All array positions have ordinary own descriptors. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

inductive ArgumentsTest where
  | count (n : Nat)
  | compare (xs : List V)
  deriving Repr, Lean.ToExpr

def ArgumentsTest.test (actuals : List V) : ArgumentsTest → Bool
  | .count n => same (num actuals.length) (num n)
  | .compare xs => same (num actuals.length) (num xs.length) && matching actuals xs

def Passed (strict : Bool) (vs : List V) : ArgumentsTest → Prop
  | .count n => same (num vs.length) (num n) = true
  | .compare xs =>
      same (num vs.length) (num xs.length) = true ∧
      Arrays.literal none (xs.map some) = some (vector xs) ∧
      vs.length = xs.length ∧ ∀ i, i < xs.length →
        ∃ x y, (ArgumentLengthView.actual strict vs).own (indexKey i) = some (.fresh x) ∧
          (vector xs).own (indexKey i) = some (.fresh y) ∧ same x y = true

theorem passed {vs : List V} {test : ArgumentsTest} (strict : Bool)
    (room : vs.length ≤ Arrays.maxLength) (ok : test.test vs = true) : Passed strict vs test := by
  cases test with
  | count => exact ok
  | compare xs =>
    obtain ⟨size,comparisons⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨len,items⟩ := matched comparisons
    have enough : xs.length ≤ Arrays.maxLength := by rw [←len]; exact room
    refine ⟨size,materialized enough,len,?_⟩
    intro i bound
    obtain ⟨x,y,xv,yv,eq⟩ := items i bound
    have ix := Nat.lt_of_lt_of_le bound enough
    refine ⟨x,y,?_,?_,eq⟩
    · rw [frame_slot strict room ix,xv]; rfl
    · rw [vector_slot enough ix,yv]; rfl

end JsProof.Test262.FunctionCallVectors
