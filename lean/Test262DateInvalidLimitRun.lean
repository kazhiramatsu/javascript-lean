import Test262DateInvalidLimitRead

/-! Execution certificate for all calls and all visits on one and
the same array, universally quantified over the clock. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidLimit
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateInvalidISO (Active Clock Invalidated Observed realm initial ready allowed)
set_option exponentiation.threshold 4096

def accept (p : Program) (ns : List Number) :=
  comparisons p.base p.tests && p.claims.accepts && decide (ns.length ≤ 16) && allowed ns

def check (p : Program) :=
  match values p.base p.entries with
  | none => false
  | some ns => accept p ns

def Verified (p : Program) : Prop :=
  ComparedAll p.base p.tests ∧ ∃ ns, Produced p.base p.entries ns ∧ p.entries.length = ns.length ∧
    ns.length ≤ 16 ∧ Initialized ns ∧
    ∀ tick, ∃ t, Loop ns tick p.claims 0 (start ns) ns t ∧ Present ns t ∧ Active t

theorem verified {p : Program} (h : check p = true) : Verified p := by
  unfold check at h
  cases computed : values p.base p.entries with
  | none => rw [computed] at h; cases h
  | some ns =>
    rw [computed] at h
    change accept p ns = true at h
    rw [accept,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have first := initialized (Nat.le_trans h.1.2 (by decide))
    have terms := produced computed
    refine ⟨checked h.1.1.1,ns,terms,terms.size,h.1.2,first,fun tick => ?_⟩
    obtain ⟨t,ran⟩ := loop tick first.array first.active (beginCursor ns) h.2 h.1.1.2
    exact ⟨t,ran,first.array.keep ran.frame,first.active.keep ran.frame⟩

end JsProof.Test262.DateInvalidLimit
