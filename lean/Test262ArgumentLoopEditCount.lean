import Test262ArgumentLoopEditSyntax

/-! Both operands of the loose equality are Numbers. Exact integer bounds justify the branch, the strict loop comparison and every postfix increment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

open Values (Number)

def equal (i k : Nat) := (Number.ofNat i).strictEqual (.ofNat k)

theorem exact_equal {i k : Nat} (a : i ≤ 2^53) (b : k ≤ 2^53) :
    equal i k = true ↔ i = k := by
  have h := Number.strict_int_iff (a:=Int.ofNat i) (b:=Int.ofNat k) a b
  exact h.trans ⟨fun e => Int.ofNat.inj e,fun e => congrArg Int.ofNat e⟩

theorem exact_guard {n i : Nat} (bound : n ≤ 2^53) (k : i < n) :
    CountedLoop.compare i n = true := by
  rw [CountedLoop.compare,Number.natural_lt (Nat.le_trans (Nat.le_of_lt k) bound) bound]
  exact decide_eq_true k

theorem exact_stop {n : Nat} (bound : n ≤ 2^53) : CountedLoop.compare n n = false := by
  rw [CountedLoop.compare,Number.natural_lt bound bound]
  exact decide_eq_false (Nat.lt_irrefl n)

theorem switched {c : Cycle} {i} (a : i ≤ 2^53) (b : c.trigger ≤ 2^53) :
    c.actions i = if equal i c.trigger then
      [defineAt c.edit,.assign "ans" (nat c.next),expectAt c.readIndex (.name "ans")]
    else [expectAt c.readIndex (.name "ans")] := by
  simp only [Cycle.actions,exact_equal a b]

theorem interval {i n left : Nat} (eq : i + (left+1) = n) :
    i < n ∧ (i+1) + left = n := by
  rw [← eq,Nat.add_succ]
  exact ⟨Nat.le_trans (Nat.le_add_right (i+1) left) (Nat.le_of_eq (Nat.succ_add i left)),
    Nat.succ_add i left⟩

end JsProof.Test262.ArgumentLoopEdit
