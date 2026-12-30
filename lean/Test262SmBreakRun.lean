import Test262SmBreakLoop

/-!
Only the global counter is shared by the two generator invocations. The exception identity comes from functionality of the actual close operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmBreak
open Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open GeneratorMeta (V flag)

structure Program where
  first : Nat
  expectedCount : Nat
  second : Nat
  raised : Nat
  expectedError : Nat
  deriving Lean.ToExpr

def approved (p : Program) := HarnessSelf.equal (number 1) (number p.expectedCount) &&
  HarnessSelf.equal (number p.raised) (number p.expectedError)

def Runs (p : Program) :=
  beginLoop (outer none) 1 (world p.first ⟨0,[]⟩) =
      some (.item (number p.first),suspended p.first 0) ∧
  Closed (outer none) (suspended p.first 0) 1 (.normal Pending.breaking)
      (.normal .breaking,exited p.first 1) ∧
  number (exited p.first 1).extra.closed = number p.expectedCount ∧
  beginLoop (outer (some p.raised)) 1 (world p.second ⟨(exited p.first 1).extra.closed,[]⟩) =
      some (.item (number p.second),suspended p.second 1) ∧
  Closed (outer (some p.raised)) (suspended p.second 1) 1 (.normal Pending.breaking)
      (.throwValue (number p.expectedError),exited p.second 1)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,HarnessSelf.same_iff,HarnessSelf.same_iff]
  constructor
  · rintro ⟨first,last⟩
    refine ⟨(nested_yield ..).2,(nested_break ..).2,first,(nested_yield ..).2,?_⟩
    rw [← last]
    exact (nested_throw ..).2
  · rintro ⟨_,_,first,_,last⟩
    have one := close_iff.mpr (nested_throw p.second 1 p.raised).2
    have two := close_iff.mpr last
    exact ⟨first,Completion.throwValue.inj (Prod.mk.inj (Option.some.inj (one.symm.trans two))).1⟩

end JsProof.Test262.SmBreak
