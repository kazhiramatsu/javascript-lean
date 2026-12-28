import ObjectTemporalClockLaw
import Test262BinaryBig
import NumberOrder

/-!
Date.now uses floor, whereas BigInt division truncates toward zero.
For every host reading in range the two resulting signed integers fit
exactly in binary64. The assertions are evaluated in program order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalClock
open Objects Objects.Temporal Objects.Temporal.Now
open Values (Number Text)
open GeneratorMeta (V key str ascii)

theorem abs_le {z : Int} {n : Nat} (lo : -(n : Int) ≤ z) (hi : z ≤ n) : z.natAbs ≤ n := by
  cases z with
  | ofNat m => exact Int.ofNat_le.mp hi
  | negSucc m => exact Int.ofNat_le.mp (Int.neg_le_neg_iff.mp lo)

theorem millisSafe (x : Now.Reading) : (millis x.ns).natAbs ≤ 2^53 := by
  obtain ⟨lo,hi⟩ := (instant_iff _).mp x.legal
  exact abs_le (Int.le_trans (by decide : -((↑((2:Nat)^53)) : Int) ≤ -limit / 1000000)
    (Int.ediv_le_ediv (by decide) lo))
    (Int.le_trans (Int.ediv_le_ediv (by decide) hi) (by decide))

theorem quotientSafe (x : Now.Reading) : (quotient x.ns).natAbs ≤ 2^53 := by
  obtain ⟨lo,hi⟩ := (instant_iff _).mp x.legal
  have cap := abs_le (n := 8640000000000000000000) lo hi
  rw [quotient,Int.natAbs_tdiv]
  exact Nat.le_trans (safe x.ns.natAbs cap) (by decide)

def Exact (n : Int) := (Number.ofInt n).finiteUnits = some (decide (n < 0), n.natAbs * 2^1074)

theorem exactValues (x : Now.Reading) :
    Exact (millis x.ns) ∧ Exact (quotient x.ns) ∧
    BinaryScript.Big.run .div x.ns 1000000 = some (.ok (quotient x.ns)) :=
  ⟨Number.int_exact (millisSafe x),Number.int_exact (quotientSafe x),rfl⟩

inductive Outcome where
  | lowerFailed | upperFailed | pass
  deriving DecidableEq, Repr

structure Readings where
  before : Now.Reading
  sample : Now.Reading
  after : Now.Reading

def compare (a b c : Number) :=
  if b.ge a then if b.le c then Outcome.pass else .upperFailed
  else .lowerFailed

def outcome (q : Readings) :=
  compare (.ofInt (millis q.before.ns)) (.ofInt (quotient q.sample.ns)) (.ofInt (millis q.after.ns))

theorem outcome_eq (q : Readings) :
    outcome q = if millis q.before.ns ≤ quotient q.sample.ns then
      (if quotient q.sample.ns ≤ millis q.after.ns then .pass else .upperFailed)
    else .lowerFailed := by
  rw [outcome,compare,Number.int_ge (quotientSafe _) (millisSafe _),
    Number.int_le (quotientSafe _) (millisSafe _)]
  simp only [decide_eq_true_eq,ge_iff_le]

theorem pass_iff (q : Readings) :
    outcome q = .pass ↔ enclosed q.before.ns q.sample.ns q.after.ns := by
  rw [outcome_eq,enclosed]
  split
  · rename_i lower
    split
    · exact ⟨fun _ => ⟨lower,by assumption⟩,fun _ => rfl⟩
    · rename_i bad
      exact ⟨fun h => (by cases h),fun h => False.elim (bad h.2)⟩
  · rename_i bad
    exact ⟨fun h => (by cases h),fun h => False.elim (bad h.1)⟩

end JsProof.Test262.TemporalClock
