import ObjectDateInstant

/-!
ECMA-262 §21.4.1.31. Compare the magnitude in units of 2^(-1074)
before truncating. The largest accepted magnitude is an exact integer.
Returning an Int to the Date slot canonicalizes either sign of zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Dates.TimeClip
open Values (Number)

def scale : Nat := 2^1074
def edge : Nat := 8640000000000000
def signed (neg : Bool) (n : Nat) : Int :=
  if neg then -Int.ofNat n else Int.ofNat n

def run (n : Number) : Epoch :=
  match n.finiteUnits with
  | none => .invalid
  | some (neg,u) =>
      if u ≤ edge * scale then .finite (signed neg (u / scale)) else .invalid

inductive Clips (n : Number) : Epoch → Prop where
  | nonfinite : n.finiteUnits = none → Clips n .invalid
  | excess : n.finiteUnits = some (neg,u) → edge * scale < u → Clips n .invalid
  | valid : n.finiteUnits = some (neg,u) → u ≤ edge * scale →
      Clips n (.finite (signed neg (u / scale)))

theorem clips (n : Number) : Clips n (run n) := by
  unfold run
  cases hit : n.finiteUnits with
  | none => exact .nonfinite hit
  | some row =>
    obtain ⟨neg,u⟩ := row
    dsimp only
    split
    · exact .valid hit (by assumption)
    · exact .excess hit (Nat.lt_of_not_ge (by assumption))

theorem run_iff {n e} : run n = e ↔ Clips n e := by
  constructor
  · rintro rfl; exact clips _
  · intro proof
    cases proof with
    | nonfinite hit => rw [run,hit]
    | excess hit big => rw [run,hit]; exact ite_eq_right (Nat.not_le_of_lt big)
    | valid hit small => rw [run,hit]; exact ite_eq_left small

theorem bounded {neg : Bool} {n : Nat} (ok : n ≤ edge) :
    (Epoch.finite (signed neg n)).Valid := by
  have bound : Int.ofNat n ≤ limit := Int.ofNat_le.mpr ok
  have nonnegative : 0 ≤ Int.ofNat n := Int.natCast_nonneg _
  have under : -limit ≤ Int.ofNat n := Int.le_trans (by decide) nonnegative
  cases neg with
  | false => exact ⟨under,bound⟩
  | true => exact ⟨Int.neg_le_neg bound,Int.le_trans (Int.neg_nonpos_of_nonneg nonnegative)
      (by decide)⟩

theorem valid (n : Number) : (run n).Valid := by
  generalize mark : run n = e
  cases run_iff.mp mark with
  | nonfinite | excess => trivial
  | valid hit small =>
    apply bounded
    have safe := Nat.div_le_div_right (c := scale) small
    rw [Nat.mul_div_cancel _ (by decide : 0 < scale)] at safe
    exact safe

theorem representable (n : Number) : (run n).safe = true := by
  have check := valid n
  cases e : run n with
  | invalid => rfl
  | finite z => rw [e] at check; exact decide_eq_true (Instant.safe check)

theorem exact {z : Int} (h : (Epoch.finite z).Valid) : run (.ofInt z) = .finite z := by
  have bound : z.natAbs ≤ edge := by
    have ok : -limit ≤ z ∧ z ≤ limit := h
    cases z with
    | ofNat n => exact Int.ofNat_le.mp ok.2
    | negSucc n => exact Int.ofNat_le.mp (Int.le_of_neg_le_neg ok.1)
  have reduced : z.natAbs * 2^1074 / scale = z.natAbs :=
    Nat.mul_div_cancel _ (by decide : 0 < scale)
  have clipped := Clips.valid (Number.int_exact (Instant.safe h)) (Nat.mul_le_mul_right _ bound)
  rw [reduced] at clipped
  refine run_iff.mpr ?_
  revert clipped
  cases z with
  | ofNat n =>
    have nonneg : ¬Int.ofNat n < 0 := Int.not_lt_of_ge (Int.natCast_nonneg _)
    rw [decide_eq_false nonneg];exact fun x => x
  | negSucc n => rw [decide_eq_true (Int.negSucc_lt_zero n)];exact fun x => x

theorem zero : run .negZero = .finite 0 ∧ run .posZero = .finite 0 := ⟨rfl,rfl⟩

end JsProof.Objects.Dates.TimeClip
