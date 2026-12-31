import ObjectTemporalSubsecondShiftSpan

/-!
Recover the sign and exact finite binary64 units even outside the safe integer interval. Captured also covers rounded results that differ from the original integer.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.SubsecondShift
open Values (Number Text)
open Rounding (orient Balanced balanced utc utc_exact checkedClock Civil)
open Resolution (Captured Saved field save)


theorem signedUnits {n q} (hit : Captured n q) :
    (Number.ofInt n).finiteUnits = some (decide (n < 0),q.natAbs * 2^1074) := by
  obtain ⟨k,units,eq⟩ := hit
  have size : q.natAbs = k := by
    rw [eq,orient]
    split
    · rw [Int.natAbs_neg]; rfl
    · rfl
  rw [size]
  cases n with
  | ofNat n => exact units
  | negSucc n =>
    rw [Number.ofInt_negSucc,decide_eq_true (Int.negSucc_lt_zero n)]
    change (Number.ofNat (n+1)).finiteUnits = some (false,k*2^1074) at units
    cases u : Number.ofNat (n+1) with
    | nan => rw [u] at units; cases units
    | signed neg m =>
      rw [u,Number.finiteUnits] at units
      split at units
      · next finite =>
        obtain ⟨rfl,value⟩ := Prod.mk.inj (Option.some.inj units)
        rw [Number.negate,Number.finiteUnits,ite_eq_left finite,value]
        rfl
      · cases units

theorem exactInput {a big sub} (h : Span a big sub) :
    (Number.ofInt (a.number big)).finiteUnits =
      some (decide (a.number big < 0),(a.number big).natAbs*2^1074) :=
  signedUnits h.number

end JsProof.Objects.Temporal.SubsecondShift
