import Test262FunctionComputeRecursion

/-!
An induction on the number of recursive edges, independent of the evaluator's budget. Equality to mathematical factorial is conditional on exact binary64 operations at every level. The small depths used by the Script reader are discharged once by the kernel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

namespace Recursive

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n * (n+1)

def represents (n : Nat) : Bool :=
  decide (NumberOps.numerator (.number (.ofNat n)) =
    some ((n : Int) * (NumberOps.scale : Int)))

theorem represented {n} (ok : represents n = true) :
    NumberOps.Exact (.number (.ofNat n)) (n : Int) := by
  unfold NumberOps.Exact
  exact of_decide_eq_true ok

/-- Check every binary64 subtraction, multiplication and stopping test.
The result can be used at any depth at which these obligations hold. -/
def exactAt (stop : Nat) : Nat → Bool
  | 0 => (Number.ofNat stop).strictEqual (Number.ofNat stop) &&
      (represents stop && represents (factorial stop))
  | d+1 =>
    let n := stop+d
    let x := Number.ofNat (n+1)
    exactAt stop d &&
      !(x.strictEqual (Number.ofNat stop)) &&
      decide (smaller x = some (.ofNat n)) &&
      decide (product (.ofNat (factorial n)) x = some (.ofNat (factorial (n+1)))) &&
      (represents (n+1) && represents (factorial (n+1)))

theorem below {stop d k} (ok : exactAt stop d = true) (le : k ≤ d) :
    exactAt stop k = true := by
  induction le with
  | refl => exact ok
  | step _ ih =>
    rw [exactAt,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨pair,_⟩,_⟩,_⟩ := ok
    rw [Bool.and_eq_true] at pair
    exact ih pair.1

def target (form : Form) (d : Nat) := Number.ofNat (form.stopping+d)
def expected (form : Form) (d : Nat) : Answer :=
  ⟨.ofNat (factorial (form.stopping+d)),d+1⟩

theorem exact_values (form : Form) {d} (ok : exactAt form.stopping d = true) :
    NumberOps.Exact (.number (target form d)) ((form.stopping+d : Nat) : Int) ∧
    NumberOps.Exact (.number (expected form d).value) ((factorial (form.stopping+d) : Nat) : Int) := by
  cases d <;> rw [exactAt,Bool.and_eq_true] at ok <;>
    obtain ⟨_,both⟩ := ok <;> rw [Bool.and_eq_true] at both <;>
    exact ⟨represented both.1,represented both.2⟩

theorem computes (strict : Bool) (form : Form) {d} (ok : exactAt form.stopping d = true) :
    Returns (allocated strict form) (target form d) (expected form d) := by
  induction d with
  | zero =>
    rw [exactAt,Bool.and_eq_true] at ok
    have halt : (allocated strict form).test (target form 0) = true := ok.1
    have x := Returns.base halt
    cases form <;> exact x
  | succ d ih =>
    rw [exactAt,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨previous,cont⟩,sub⟩,mul⟩,_⟩ := ok
    rw [Bool.not_eq_true'] at cont
    exact Returns.recursive (c := allocated strict form) (x := target form (d+1))
      (y := target form d) (z := (expected form (d+1)).value)
      cont (self strict form _) (of_decide_eq_true sub) (ih previous) (of_decide_eq_true mul)

theorem exact_budget (strict : Bool) (form : Form) {d k} (ok : exactAt form.stopping d = true) :
    call (allocated strict form) k (target form d) = some (expected form d) ↔ d < k := by
  rw [call_iff]
  exact ⟨fun h => h.2,fun n => ⟨computes strict form ok,n⟩⟩

theorem zero_to_three : exactAt 0 3 = true := by kernel_rfl

theorem one_to_three : exactAt 1 2 = true := by kernel_rfl

theorem three (strict : Bool) (form : Form) :
    call (allocated strict form) 4 (.ofNat 3) =
      some ⟨.ofNat 6,(if form = .inline then 4 else 3)⟩ := by
  cases form with
  | inline => exact (exact_budget strict .inline (d := 3) (k := 4) zero_to_three).mpr (by decide)
  | named => exact (exact_budget strict .named (d := 2) (k := 4) one_to_three).mpr (by decide)
  | anonymous => exact (exact_budget strict .anonymous (d := 2) (k := 4) one_to_three).mpr (by decide)
  | declaration => exact (exact_budget strict .declaration (d := 2) (k := 4) one_to_three).mpr (by decide)

end Recursive

end JsProof.Test262.FunctionCompute
