import Test262FunctionProtoFieldsAccess

/-! Tie the descriptor fields to the actual source and carry the deletion into all following assertions. Both accessor layouts have an independent observation trace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProtoFields
open Objects
open Values (Datum Text)
open ThrowType (ascii)
open ThrowType (Name Side Accessors Invocation Store invoke proto)

structure Program where
  value : Nat
  writable : Bool
  enumerable : Bool
  configurable : Bool
  rows : List Observation
  deriving Lean.ToExpr

def check (p : Program) :=
  (decide (p.value = 0) && !p.writable && !p.enumerable && p.configurable) &&
    p.rows.all Observation.check

def Runs (p : Program) (a : Accessors) : Prop :=
  Resolves (initial a) ∧
  Test262.Properties.Probed invoke (initial a) proto lengthKey (num p.value) (num 1)
    p.writable (after a []) ∧
  Trace (after a []) p.rows (after a (log a [] p.rows))

structure Verified (p : Program) : Prop where
  value : p.value = 0
  writable : p.writable = false
  enumerable : p.enumerable = false
  configurable : p.configurable = true
  spec : Runs p (ThrowType.standard ThrowType.thrower)
  split : Runs p ThrowType.splitLayout

theorem negative {b : Bool} (h : (!b) = true) : b = false := by cases b <;> first | rfl | cases h

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨fields,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨attrs,c⟩ := Bool.and_eq_true_iff.mp fields
  obtain ⟨flags,e⟩ := Bool.and_eq_true_iff.mp attrs
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp flags
  have val := of_decide_eq_true v
  have nonwrite := negative w
  have runs : ∀ a, Admitted a → Runs p a := by
    intro a valid
    refine ⟨(resolves a []).1,?_,traced valid rows []⟩
    rw [val,nonwrite]
    exact tested a
  exact ⟨val,nonwrite,negative e,c,runs _ baseline,runs _ separated⟩

end JsProof.Test262.FunctionProtoFields
