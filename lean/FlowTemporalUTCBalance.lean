import FlowTemporalUTCCandidate

/-!
The independently stated calendar split and the computed exact duration determine each other.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a : Civil} {d : Date} {t : Time} {x y z n : Int} {m : Nat}

open Exact
variable {back since : Bool} {b z' : Civil} {result : Duration}

theorem boundary_iff : edge back a b n x = true ↔ Boundary back a b n x := by
  refine ⟨boundary,fun h => ?_⟩
  rw [Exact.edge,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨⟨h.sign,h.allowed⟩,h.next⟩

theorem adjusted_split (h : Split a b z' n) : adjust a b = some z' ∧
    good a b z' n = true ∧ candidate (toward a b) a z' = n := by
  refine ⟨utc_iff.mpr ⟨h.adjusted.valid,h.adjusted.exact⟩,?_,unique_candidate h.months⟩
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,boundary_iff]
  refine ⟨⟨⟨⟨h.adjusted.sameClock,h.adjusted.day⟩,h.years⟩,h.months⟩,?_⟩
  unfold suitable
  dsimp only
  rw [← h.anchor.add]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.anchor.index,h.anchor.valid⟩

theorem exact_calendar_iff : calendar since a b = some result ↔ Calendar since a b result := by
  refine ⟨exact_calendar,?_⟩
  rintro ⟨target,k,sp,balance⟩
  obtain ⟨adj,ok,key⟩ := adjusted_split sp
  have matched : matchesDate since a target k result = true :=
    Bool.and_eq_true_iff.mpr ⟨balance.valid,decide_eq_true balance.days⟩
  rw [Exact.calendar,adj,Option.bind_some,key,finish]
  dsimp only
  rw [← balance.fields,ok,matched]
  rfl

end JsProof.Test262.TemporalCivilOrder
