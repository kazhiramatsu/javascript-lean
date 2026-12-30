import ObjectIntlDateMirrorOffset
import ObjectTemporalZoneParse

/-!
ECMA-402 §11.1.3 and the Temporal numeric-zone formatter use the same sign and two ASCII decimal fields. Each valid numeric zone survives a format and parse round trip. In particular all signed zeros use '+'.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZone
open Values (Text)
open Temporal.ISO (Digits zoneOffset)
open Temporal.ZoneString (label two)
open DateMirror (Numeric number offset_iff)

theorem glyph {n : Nat} (ok : n < 10) : 48 ≤ 48+n ∧ 48+n ≤ 57 :=
  ⟨Nat.le_add_right _ _,Nat.add_le_add_left (show n ≤ 9 from Nat.le_of_lt_succ ok) 48⟩

theorem pair {n : Nat} (ok : n < 100) (rest : Text) :
    Digits 2 0 (two n ++ rest) n rest := by
  have hi : n / 10 < 10 := (Nat.div_lt_iff_lt_mul (by decide)).mpr ok
  apply Digits.step (glyph hi)
  apply Digits.step (glyph (Nat.mod_lt n (by decide : 0 < 10)))
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.zero_add,Nat.div_add_mod]
  exact .stop

theorem magnitude (neg h m) :
    (number neg h m).natAbs = h * 60 + m := by
  have cast : (↑h * 60 + ↑m : Int) = ↑(h * 60 + m) := by rw [Int.natCast_add,Int.natCast_mul];rfl
  cases neg
  · change (↑h * 60 + ↑m : Int).natAbs = _
    rw [cast]; rfl
  · change (-(↑h * 60 + ↑m) : Int).natAbs = _
    rw [Int.natAbs_neg,cast];rfl

theorem small {s n} (input : Numeric s n) : n.natAbs < 1440 := by
  cases input with
  | @utc neg t h u m _ _ _ hlt mlt =>
    rw [magnitude]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left mlt (h*60))
      (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right 60 hlt)

theorem normalizeSign (n : Int) :
    number (decide (n < 0)) (n.natAbs/60) (n.natAbs%60) = n := by
  have eq : ((n.natAbs/60 : Nat) : Int) * 60 + ↑(n.natAbs%60) = ↑n.natAbs := by
    have yes := congrArg Int.ofNat (Nat.div_add_mod n.natAbs 60)
    rw [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.mul_comm] at yes
    exact yes
  unfold number
  rw [eq]
  cases n with
  | ofNat k => rw [decide_eq_false (show ¬ Int.ofNat k < 0 from Int.not_lt.mpr (Int.natCast_nonneg k))];rfl
  | negSucc k => rw [decide_eq_true (Int.negSucc_lt_zero k)];rfl

theorem roundtrip {n : Int} (ok : n.natAbs < 1440) :
    zoneOffset (label (some n)) = some n := by
  have h : n.natAbs/60 < 24 := (Nat.div_lt_iff_lt_mul (by decide)).mpr ok
  have m : n.natAbs%60 < 60 := Nat.mod_lt _ (by decide)
  have sh : DateMirror.Sign (label (some n)) (decide (n<0))
      (two (n.natAbs/60) ++ 58::two (n.natAbs%60)) := by
    rw [label]
    by_cases neg : n < 0
    · rw [ite_eq_left neg,decide_eq_true neg]; exact .negative
    · rw [ite_eq_right neg,decide_eq_false neg]; exact .positive
  apply offset_iff.mpr
  have parsed := DateMirror.Numeric.utc sh (pair (Nat.lt_trans h (by decide)) _)
    (.colon (pair (Nat.lt_trans m (by decide)) [])) h m
  rw [normalizeSign] at parsed
  exact parsed

def normalize (raw : Text) := (zoneOffset raw).map fun n => label (some n)

theorem stable {input output : Text} (ok : normalize input = some output) :
    normalize output = some output := by
  unfold normalize at *
  cases seen : zoneOffset input with
  | none => rw [seen] at ok;cases ok
  | some n =>
    rw [seen] at ok
    cases ok
    rw [roundtrip (small (offset_iff.mp seen))];rfl

theorem same_iff {x y i j} (a : Numeric x i) (b : Numeric y j) :
    normalize x = normalize y ↔ i = j := by
  rw [normalize,normalize,offset_iff.mpr a,offset_iff.mpr b]
  constructor
  · intro eq
    have labels : label (some i) = label (some j) := Option.some.inj eq
    have hit := roundtrip (small a)
    rw [labels,roundtrip (small b)] at hit
    exact (Option.some.inj hit).symm
  · intro eq;rw [eq]

end JsProof.Objects.Intl.DateZone
