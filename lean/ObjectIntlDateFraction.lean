import ObjectIntlDateClipResult

/-!
TimeClip collapses every finite binary64 input of magnitude strictly below one millisecond to the same integer. Neither sign nor the exact subnormal unit survives. The second endpoint is deliberately arbitrary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
set_option exponentiation.threshold 4096
open Values (Number)
open Dates.TimeClip (scale edge)
open DateClip (inputs run)

def Tiny (x : Number) :=
  ∃ neg u, x.finiteUnits = some (neg,u) ∧ u < scale

theorem zero {x} (small : Tiny x) : Dates.TimeClip.run x = .finite 0 := by
  obtain ⟨neg,u,hit,lt⟩ := small
  have bound : u ≤ edge * scale := Nat.le_trans (Nat.le_of_lt lt)
    (Nat.le_mul_of_pos_left scale (show 0 < edge by decide))
  have clip := Dates.TimeClip.Clips.valid hit bound
  rw [Nat.div_eq_of_lt lt] at clip
  exact Dates.TimeClip.run_iff.mpr (by cases neg <;> exact clip)

theorem same {x} (small : Tiny x) (y : Option Number) :
    inputs x y = inputs .posZero y := by
  rw [inputs,zero small,inputs,Dates.TimeClip.zero.2]

theorem zero_iff {x : Number} : Dates.TimeClip.run x = .finite 0 ↔ Tiny x := by
  refine ⟨?_,zero⟩
  intro eq
  cases h : x.finiteUnits with
  | none => rw [Dates.TimeClip.run,h] at eq; cases eq
  | some row =>
    obtain ⟨neg,u⟩ := row
    refine ⟨neg,u,h,?_⟩
    rw [Dates.TimeClip.run,h] at eq
    change (if u ≤ edge * scale then Dates.Epoch.finite (Dates.TimeClip.signed neg (u/scale))
      else .invalid) = .finite 0 at eq
    split at eq
    · have div : u / scale = 0 := by
        have value := Dates.Epoch.finite.inj eq
        cases neg with
        | false => exact Int.ofNat_inj.mp value
        | true => exact Int.ofNat_inj.mp (Int.neg_eq_zero.mp value)
      have low := (Nat.div_lt_iff_lt_mul (by decide : 0 < scale)).mp
        (show u / scale < 1 by rw [div];decide)
      rw [Nat.one_mul] at low; exact low
    · cases eq

theorem equal_run {S : Type} {x} (small : Tiny x)
    {brand : Slots} {i} (ok : brand i Service.dateTime.name = true)
    (ops : Strings.Ops S) proto (h : Heap S) y parts :
    run brand i ops proto h x y parts = run brand i ops proto h .posZero y parts :=
  DateClip.agrees (same small y) ok ops proto h parts

end JsProof.Objects.Intl.DateFraction
