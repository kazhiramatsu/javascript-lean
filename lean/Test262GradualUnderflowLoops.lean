import Test262GradualUnderflowFill
import ObjectStringSeriesUnits

/-!
Operational derivations for both loops. The forward trace starts at the single-argument Array constructor and stores before multiplying. The reverse trace records the first nonzero test, the subtraction, the two reads in the strict comparison, doubling, the postfix decrement and the final false guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

open Objects.Arrays (Constructs maxLength)
open Objects.Strings.Series (Sum addition exact_bound)

theorem Writes.unique (a : Writes h n i x t) (b : Writes h n i x u) : t = u := by
  obtain ⟨_,_,node,_,_,_,written,rfl,_⟩ := a
  obtain ⟨_,_,node',_,_,_,write',rfl,_⟩ := b
  cases node.symm.trans node'
  cases written.symm.trans write'
  rfl

inductive Forward (stop : Nat) : Nat → Store → Number → Prop
  | begin : Constructs (some 1) [num (stop+1)] (some o) → base.node 2 = none →
      base.allocate o = (2,h) → Forward stop 0 h (Number.ofNat 1)
  | update : Forward stop i h x → (Number.ofNat i).le (Number.ofNat stop) = true →
      Writes h (stop+1) i x t → ObjectBox.numeric true x half = some y →
      Sum i 1 → Forward stop (i+1) t y

theorem Forward.unique (a : Forward n i h x) (b : Forward n i t y) : h = t ∧ x = y := by
  induction a generalizing t y with
  | begin make _ alloc =>
    cases b with
    | begin make' _ alloc' =>
      cases make.run.symm.trans make'.run
      cases alloc.symm.trans alloc'
      exact ⟨rfl,rfl⟩
  | update _ _ step mul _ ih =>
    cases b with
    | update prev _ step' mul' =>
      obtain ⟨rfl,rfl⟩ := ih prev
      exact ⟨step.unique step',Option.some.inj (mul.symm.trans mul')⟩

theorem fill (small : n+1 ≤ 65536) (count : i ≤ n+1) :
    Forward n i (heap (n+1) sample i) (sample i) := by
  have size : n+1 ≤ maxLength := Nat.le_trans small (by decide)
  induction i with
  | zero =>
    obtain ⟨make,fresh,alloc⟩ := created sample size
    rw [start]
    exact .begin make fresh alloc
  | succ i ih =>
    have yes := Nat.le_of_succ_le_succ count
    have stop := Nat.le_trans (Nat.le_succ n) small
    have cmp := (Number.natural_le (exact_bound (Nat.le_trans yes stop))
      (exact_bound stop)).trans (decide_eq_true yes)
    have prev := Nat.le_of_succ_le count
    exact .update (ih prev) cmp ((filled sample size prev).write count) (next i)
      (addition (Nat.le_trans count small))

theorem exit (small : n+1 ≤ 65536) :
    Forward n (n+1) (heap (n+1) sample (n+1)) (sample (n+1)) ∧
    (Number.ofNat (n+1)).le (Number.ofNat n) = false :=
  ⟨fill small (Nat.le_refl _),(Number.natural_le (exact_bound small)
    (exact_bound (Nat.le_trans (Nat.le_succ n) small))).trans
      (decide_eq_false (Nat.not_succ_le_self n))⟩

inductive Reverse (h : Store) : Nat → Prop
  | done : (Number.ofNat 0).gt (Number.ofNat 0) = false → Reverse h 0
  | step : (Number.ofNat (i+1)).gt (Number.ofNat 0) = true →
      Reads h (i+1) x → x.strictEqual .posZero = false →
      Sum i 1 → Reads h i prev → Reads h (i+1) again →
      ObjectBox.numeric true again twice = some doubled → prev.strictEqual doubled = true →
      Sum i 1 → Reverse h i → Reverse h (i+1)

theorem review (ready : Filled n sample n) (limit : i ≤ 1074) (inside : i < n) :
    Reverse (heap n sample n) i := by
  induction i with
  | zero => exact .done (by kernel_rfl)
  | succ i ih =>
    have pred := Nat.lt_of_succ_lt inside
    have val := ready.read inside
    have small : i+1 ≤ 65536 := Nat.le_trans limit (by decide)
    have yes := (Number.natural_gt (exact_bound small) (by decide : 0 ≤ 2^53)).trans
      (decide_eq_true (Nat.succ_pos i))
    obtain ⟨nonzero,_,hit,eq⟩ := adjacent limit (Nat.succ_pos i)
    exact .step yes val nonzero (addition small) (ready.read pred) val hit eq
      (addition small) (ih (Nat.le_of_succ_le limit) pred)

def terminal := heap 1076 sample 1076

theorem ready : Filled 1076 sample 1076 :=
  filled sample (by decide) (Nat.le_refl _)

theorem written : Forward 1075 1076 terminal Number.posZero :=
  (exit (by decide : 1075+1 ≤ 65536)).1

theorem verified : Reverse terminal 1074 := review ready (Nat.le_refl _) (by decide)

theorem final_slots (done : Forward 1075 1076 h x) :
    h = terminal ∧ x = Number.posZero ∧
      ∀ j, j < 1076 → Reads h j (sample j) := by
  obtain ⟨rfl,rfl⟩ := written.unique done
  exact ⟨rfl,rfl,fun _ yes => ready.read yes⟩

end JsProof.Test262.GradualUnderflow
