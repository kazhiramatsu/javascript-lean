import ObjectIntlDurationSingle

/-!
Closed bounds for a single component. Years, months and weeks each stop below 2^32. All other units use normalized nanoseconds with a strict 2^53 second limit. Both signs have the identical boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Temporal.Duration (directions fields directions_iff normalized valid)

def Axis.calendar (k : Axis) := k = Axis.years ∨ k = .months ∨ k = .weeks

def Axis.scale : Axis → Nat
  | .days => 86400 * 1000000000
  | .hours => 3600 * 1000000000
  | .minutes => 60 * 1000000000
  | .seconds => 1000000000
  | .milliseconds => 1000000
  | .microseconds => 1000
  | .nanoseconds => 1
  | _ => 0

def ceiling := 1000000000 * 2^53

def Axis.below (k : Axis) (n : Nat) : Bool :=
  if k.scale = 0 then decide (n < 2^32) else decide (n * k.scale < ceiling)

theorem Axis.uniform (k : Axis) (z : Int) : directions (k.put {} z).fields = true := by
  rw [directions,Bool.or_eq_true]
  cases Int.le_total 0 z with
  | inl ok =>
    refine Or.inl ?_
    cases k <;> simp only [Axis.put,fields,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] <;>
      repeat' first | exact ok | exact Int.le_refl _ | constructor
  | inr ok =>
    refine Or.inr ?_
    cases k <;> simp only [Axis.put,fields,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] <;>
      repeat' first | exact ok | exact Int.le_refl _ | constructor

theorem Axis.normal (k : Axis) (z : Int) :
    (k.put {} z).normalized = z * Int.ofNat k.scale := by
  cases k <;> simp only [Axis.put,normalized,Int.zero_mul,Int.zero_add,Int.add_zero,Int.mul_assoc] <;>
    first | rfl | exact (Int.mul_one _).symm | exact (Int.mul_zero _).symm

theorem Axis.classified (k : Axis) (z : Int) : (k.put {} z).valid = k.below z.natAbs := by
  rw [valid,k.uniform,Bool.true_and,k.normal,Int.natAbs_mul,show (Int.ofNat k.scale).natAbs = k.scale from rfl]
  have small : (Int.natAbs 0) < 2^32 := by decide
  have short : 0 < 1000000000 * 2^53 := by decide
  cases k <;> simp only [Axis.put,below,scale,small,Nat.mul_zero,short,ceiling,
    true_and,and_true] <;> rfl

theorem Axis.symmetric (k : Axis) (z : Int) :
    (k.put {} (-z)).valid = (k.put {} z).valid := by
  rw [k.classified,k.classified,Int.natAbs_neg]

end JsProof.Objects.Intl.Duration
