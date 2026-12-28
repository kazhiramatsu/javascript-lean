import ObjectTemporalNow

/-!
SystemUTCEpochMilliseconds uses floor. The expression that divides
epochNanoseconds by a BigInt uses truncation toward zero. A Script
that compares these readings needs hypotheses on its clock as well
as bounds on each instant.
-/
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Now

def millis (ns : Int) := ns / 1000000
def quotient (ns : Int) := ns.tdiv 1000000

def enclosed (before sample after : Int) : Prop :=
  millis before ≤ quotient sample ∧ quotient sample ≤ millis after

theorem ordered {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    enclosed a b c := by
  change ↑(a / 1000000) ≤ (↑(b / 1000000) : Int) ∧
    ↑(b / 1000000) ≤ (↑(c / 1000000) : Int)
  exact ⟨Int.ofNat_le.mpr (Nat.div_le_div_right ab),Int.ofNat_le.mpr (Nat.div_le_div_right bc)⟩

theorem safe (n : Nat) (bound : n ≤ 8640000000000000000000) :
    n / 1000000 ≤ 9007199254740991 :=
  Nat.le_trans (Nat.div_le_div_right bound) (by decide)

/-- A backwards step can fail the upper bound even after the epoch. -/
theorem rewound :
    ∃ a b c : Reading, 0 ≤ a.ns ∧ a.ns ≤ b.ns ∧ 0 ≤ c.ns ∧
      ¬enclosed a.ns b.ns c.ns :=
  ⟨⟨0,by decide⟩,⟨1000000,by decide⟩,⟨0,by decide⟩,by decide,by decide,by decide,
   fun ok => (by decide : ¬ ((1 : Int) ≤ 0)) ok.2⟩

/-- Even a constant clock is insufficient just before the epoch. -/
theorem frozen_negative :
    ∃ s : Reading, millis s.ns = -1 ∧ quotient s.ns = 0 ∧ ¬enclosed s.ns s.ns s.ns :=
  ⟨⟨-1,by decide⟩,by decide,by decide,fun ok => (by decide : ¬ quotient (-1) ≤ millis (-1)) ok.2⟩

end JsProof.Objects.Temporal.Now
