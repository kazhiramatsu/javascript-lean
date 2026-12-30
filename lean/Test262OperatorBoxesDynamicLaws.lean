import Test262OperatorBoxesDynamicRun

/-!
Quantify separately over every permitted compilation policy and every sequence of valid readings. Refuse a call of the empty Function constructor at any program point if the policy blocks it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxesDynamic
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V)
open Dates.CallNow (Reading)
open Test262.DynamicFunction (Host Builder Trace)

structure Row where
  request : Request
  expected : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Row
abbrev Clock := Nat → Reading

def test (host : Host) (clock : Reading) (row : Row) : Bool :=
  match construct host clock row.request with
  | none => false
  | some i => decide ((!ObjectBox.truth (.object i)) = row.expected)

def Observed (host : Host) (clock : Reading) (row : Row) :=
  ∃ i, Built host clock row.request i ∧ row.expected = false

theorem test_iff {host clock row} :
    test host clock row = true ↔ Observed host clock row := by
  constructor
  · rw [test]
    cases r : construct host clock row.request with
    | none => intro h; cases h
    | some i =>
      change decide (false = row.expected) = true → _
      exact fun h => ⟨i,construct_iff.mp r,(of_decide_eq_true h).symm⟩
  · rintro ⟨i,r,eq⟩
    rw [test,construct_iff.mpr r,eq]
    rfl

inductive Accepted (host : Host) (clock : Clock) : Nat → Program → Prop where
  | endScript : Accepted host clock i []
  | next : Observed host (clock i) row → Accepted host clock (i+1) rest →
      Accepted host clock i (row :: rest)

def check (host : Host) (clock : Clock) : Nat → Program → Bool
  | _,[] => true
  | i,row::rest => test host (clock i) row && check host clock (i+1) rest

theorem checked {host clock i p} :
    check host clock i p = true ↔ Accepted host clock i p := by
  constructor
  · induction p generalizing i with
    | nil => exact fun _ => .endScript
    | cons row rest ih =>
      rw [check,Bool.and_eq_true,test_iff]
      exact fun h => .next h.1 (ih h.2)
  · intro ok
    induction ok with
    | endScript => rfl
    | next good _ ih => rw [check,test_iff.mpr good,ih]; rfl

def approved (p : Program) := check allow (fun _ => zero) 0 p

def Runs (p : Program) :=
  ∀ (host : Host), host source = true → ∀ clock, Accepted host clock 0 p

theorem every_clock {host : Host} (yes : host source = true) (clock : Clock) (i p) :
    check host clock i p = check allow (fun _ => zero) i p := by
  induction p generalizing i with
  | nil => rfl
  | cons row rest ih =>
    rw [check,check,ih,test,test,uniform yes]

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok host yes clock
    exact checked.mp ((every_clock yes clock 0 p).trans ok)
  · exact fun run => checked.mpr (run allow rfl (fun _ => zero))

theorem denied {host : Host} (no : host source = false) (clock : Clock) (p q i b) :
    check host clock i (p ++ Row.mk .function b :: q) = false := by
  induction p generalizing i with
  | nil =>
    rw [List.nil_append,check,test]
    change ((match construct host (clock i) .function with
      | none => false
      | some j => decide ((!ObjectBox.truth (.object j)) = b)) && _) = _
    rw [deny no]
    rfl
  | cons row rest ih => rw [List.cons_append,check,ih,Bool.and_false]

end JsProof.Test262.OperatorBoxesDynamic
