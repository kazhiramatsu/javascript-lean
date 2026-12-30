import Test262DateFieldThrowRead

/-! The executable check compares the two source numbers, independently
of the throw in the alternate method. Wrong expected values are rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)

def check (p : Program) :=
  decide (p.numericThrow = p.expected) && p.groups.all admissible

structure Verified (p : Program) : Prop where
  intrinsic : DateStatics.Ready
  method : DateStatics.Loads 5 "UTC" (.object 9)
  iterated : ∀ log : Log, ∃ tail, Traversed p p.groups 0 log p.groups.length tail ∧
    tail.length = log.length + p.groups.length
  same : agrees p

theorem verified (h : check p = true) : Verified p := by
  obtain ⟨eq,safe⟩ := Bool.and_eq_true_iff.mp h
  have numbers : p.numericThrow = p.expected := of_decide_eq_true eq
  have same : agrees p := (Values.Number.sameValue_iff _ _).mpr (by rw [numbers])
  refine ⟨DateStatics.ready,DateUtc.method,?_,same⟩
  intro log
  have run := traversed same safe 0 log
  rw [Nat.zero_add] at run
  exact run

theorem rejects (mismatch : p.numericThrow ≠ p.expected) : check p = false := by
  rw [check,decide_eq_false mismatch]
  rfl

end JsProof.Test262.DateFieldThrow
