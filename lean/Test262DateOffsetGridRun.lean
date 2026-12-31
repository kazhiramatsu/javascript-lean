import Test262DateOffsetGridRead

/-! All initial worlds and every ordered tuple in the requested
fraction. The harness comparison is SameValue, including the sign
of zero at the arithmetic and JavaScript representation levels. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)

structure Verified (p : Program) : Prop where
  accepted : Part p.part
  complete : ∀ (S : Type) (o : Object),
    Exact (S:=S) (work o p.part) (visits p.part) (tests p.part)
  canonical_map : ∀ {S : Type} {o : Object} {w t : World S} {d c i : Nat},
    work o p.part w t d c → i < size → ∃ a b : World S, baseline o i a b 7 0
  observed : ∀ {S : Type} {o : Object} {w t : World S} {d c i j k m : Nat},
    work o p.part w t d c → start p.part ≤ i → i < boundary p.part →
    j < size → k < size → m < size → ∃ a b : World S, cell o i j k m a b 10 4
  comparisons : ∀ i, i < size → Compared i
  signed : Values.Number.sameValue .posZero .posZero = true ∧
    Values.Number.sameValue .negZero .posZero = false
  counts : visits p.part = 273 + 10 * cells p.part ∧ tests p.part = 4 * cells p.part

theorem verified (ok : check p = true) : Verified p := by
  have valid : 1 ≤ p.part ∧ p.part ≤ 8 := of_decide_eq_true ok
  have h := part valid.1 valid.2
  exact ⟨h,fun _ o => exact_cost o h,fun run => measured_at run,fun run => all_indices run h,
    fun _ hi => compared hi,OffsetQuery.positive_zero.2,(totals h).1,(totals h).2.1⟩

end JsProof.Test262.DateOffsetGrid
