import Test262RadixCall
import ObjectStringSeriesUnits

/-!
A triangular iteration over the alphabetic digits. The upper bound for
the inner loop depends on the current outer counter. Prove that every
comparison agrees with String.fromCharCode rather than unrolling all
351 iterations of the largest supported Script.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

namespace JsProof.Test262.NumberRadix.Alphabet
open Values Objects
open Strings.Series (Sum Singleton addition single fromCode)

structure Program where
  first : Nat
  last : Nat
  start : Nat
  shift : Nat
  deriving Lean.ToExpr

def Bounds (p : Program) : Prop :=
  10 ≤ p.start ∧ p.start < p.first ∧ p.first ≤ p.last ∧ p.last ≤ 36 ∧ p.shift ≤ 255

def Active (p : Program) (r i : Nat) : Prop :=
  p.first ≤ r ∧ r ≤ p.last ∧ p.start ≤ i ∧ i < r

theorem starts (h : Bounds p) : Active p p.first p.start :=
  ⟨Nat.le_refl _,h.2.2.1,Nat.le_refl _,h.2.1⟩

theorem limits (h : Bounds p) (hit : Active p r i) :
    10 ≤ i ∧ i < 36 ∧ Valid r := by
  have low := Nat.le_trans h.1 hit.2.2.1
  have high := Nat.le_trans hit.2.1 h.2.2.2.1
  have below := hit.2.2.2
  exact ⟨low,Nat.lt_of_lt_of_le below high,Nat.le_trans (by decide : 2 ≤ 10)
    (Nat.le_trans low (Nat.le_of_lt below)),high⟩

def Tests (r i last : Nat) : Prop :=
  (Number.ofNat r).le (.ofNat last) = true ∧
  (Number.ofNat i).lt (.ofNat r) = true ∧ Sum r 1 ∧ Sum i 1 ∧
  (Number.ofNat r).lt (.ofNat r) = false ∧
  (Number.ofNat (last+1)).le (.ofNat last) = false

theorem counters (h : Bounds p) (hit : Active p r i) : Tests r i p.last := by
  obtain ⟨_,small,_,high⟩ := limits h hit
  have a := Nat.le_trans high (by decide : 36 ≤ 2^53)
  have b := Nat.le_trans h.2.2.2.1 (by decide : 36 ≤ 2^53)
  have c := Nat.le_trans (Nat.le_of_lt small) (by decide : 36 ≤ 2^53)
  have d := Nat.le_trans (Nat.succ_le_succ h.2.2.2.1) (by decide : 37 ≤ 2^53)
  exact ⟨(Number.natural_le a b).trans (decide_eq_true hit.2.1),
    (Number.natural_lt c a).trans (decide_eq_true hit.2.2.2),
    addition (Nat.le_trans (Nat.succ_le_succ high) (by decide)),
    addition (Nat.le_trans small (by decide)),Number.lt_irrefl _,
    (Number.natural_le d b).trans (decide_eq_false (Nat.not_succ_le_self _))⟩

def call (r i : Nat) :=
  evaluate (.primitive (.ofNat i)) (.numeric (.ofNat r))

theorem lookup (h : Bounds p) (hit : Active p r i) :
    call r i = some (.text [87+i]) := by
  obtain ⟨low,_,base⟩ := limits h hit
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 10) low
  have one := one_digit base pos hit.2.2.2
  have letter : code i = 87+i := ite_eq_right (Nat.not_lt_of_ge low)
  have small := Nat.le_trans base.2 (by decide : 36 ≤ 2^53)
  have spec : Spells r (.ofNat i) [87+i] := by rw [← letter]; exact .digit one
  exact evaluate_iff.mpr ⟨resolves _,receiver _,r,ArraySearch.trunc_nat small,base,spec⟩

structure Compared (p : Program) (r i : Nat) : Prop where
  loops : Tests r i p.last
  sum : Sum i p.shift
  unit : Singleton (i+p.shift)
  equal : call r i = (fromCode (.ofNat (i+p.shift))).map Outcome.text

theorem compared_iff (h : Bounds p) (hit : Active p r i) :
    Compared p r i ↔ p.shift = 87 := by
  have small := (limits h hit).2.1
  have bound : i + p.shift < 65536 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt small) h.2.2.2.2) (by decide)
  have unit := single bound
  have rhs := unit.2.2.2
  constructor
  · intro ok
    have eq := ok.equal
    rw [lookup h hit,rhs] at eq
    have letter : 87+i = i+p.shift :=
      (List.cons.inj (Outcome.text.inj (Option.some.inj eq))).1
    rw [Nat.add_comm 87] at letter
    exact (Nat.add_left_cancel letter).symm
  · intro ok
    refine ⟨counters h hit,addition (Nat.le_of_lt bound),unit,?_⟩
    rw [lookup h hit,rhs,ok,Nat.add_comm i]
    rfl

def check (p : Program) : Bool :=
  decide (10 ≤ p.start ∧ p.start < p.first ∧ p.first ≤ p.last ∧ p.last ≤ 36 ∧ p.shift ≤ 255)
    && decide (code p.start = p.start + p.shift)

def Verified (p : Program) :=
  Bounds p ∧ ∀ r i, Active p r i → Compared p r i

theorem verified : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨b,eq⟩
    rw [code,ite_eq_right (Nat.not_lt_of_ge b.1),Nat.add_comm 87] at eq
    exact ⟨b,fun _ _ hit => (compared_iff b hit).mpr (Nat.add_left_cancel eq).symm⟩
  · rintro ⟨b,each⟩
    have eq := (compared_iff b (starts b)).mp (each _ _ (starts b))
    exact ⟨b,by rw [code,ite_eq_right (Nat.not_lt_of_ge b.1),eq,Nat.add_comm]⟩

end JsProof.Test262.NumberRadix.Alphabet
