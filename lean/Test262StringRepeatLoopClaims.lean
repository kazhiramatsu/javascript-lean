import Test262StringRepeatLoopRepeat

/-! A nonempty count determines its repeated block. The final equality
can thus be decided without materializing either large output. A count
of zero is treated independently, including distinct blocks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringRepeatLoop
open Objects
open Strings.Build (Method Fits copies copies_step copies_length copies_valid)
open StringScripts (World)
open Values (Number Text)

def agrees (n : Nat) (a b : Text) :=
  if n = 0 then true else decide (a = b)

theorem agrees_iff {n : Nat} {a b : Text} :
    agrees n a b = true ↔ copies a n = copies b n := by
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n =>
    rw [agrees,ite_eq_right (Nat.succ_ne_zero n),decide_eq_true_eq]
    constructor
    · rintro rfl; rfl
    · intro same
      have eq := congrArg List.length same
      rw [copies_length,copies_length] at eq
      have len := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) eq
      have first := congrArg (List.take a.length) same
      rw [copies,copies,List.take_left,len,List.take_left] at first
      exact first

structure Probe where
  n : Nat
  expected : Text
  deriving Lean.ToExpr

def probe (s : Text) (p : Probe) :=
  supported s p.n && decide (copies s p.n = p.expected)

def Passed (s : Text) (p : Probe) := Repeated s p.n p.expected

theorem passed {s p} (ok : probe s p = true) : Passed s p := by
  obtain ⟨good,same⟩ := Bool.and_eq_true_iff.mp ok
  rw [Passed,← of_decide_eq_true same]
  exact repeats (admitted good)

structure Program where
  base : Text
  probes : List Probe
  increment : Text
  block : Text
  count : Nat
  deriving Lean.ToExpr

def check (p : Program) :=
  p.probes.all (probe p.base) && supported p.increment p.count &&
    supported p.block p.count && agrees p.count p.increment p.block

def Verified (p : Program) :=
  (∀ x ∈ p.probes, Passed p.base x) ∧
  ∃ t, Loop p.increment p.count initial p.count t ∧
    t.counter = .ofNat p.count ∧ Repeated p.block p.count t.text ∧
    ∀ k u, Loop p.increment p.count initial k u → k = p.count ∧ u = t

theorem every {s : Text} {ps : List Probe} (ok : ps.all (probe s) = true) :
    ∀ x ∈ ps, Passed s x := by
  intro x mem
  induction mem with
  | head => exact passed (Bool.and_eq_true_iff.mp ok).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,agrees_iff] at ok
  have before := admitted ok.1.1.2
  have run := from_zero before.input.1 before.count before.bound
  refine ⟨every ok.1.1.1,_,run,rfl,?_,fun _ _ other => other.unique run⟩
  change Repeated _ _ (copies p.increment p.count)
  rw [ok.2]
  exact repeats (admitted ok.1.2)

end JsProof.Test262.StringRepeatLoop
