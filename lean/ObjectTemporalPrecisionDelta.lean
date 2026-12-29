import ObjectTemporalPrecisionStep
import ObjectTemporalExactDifference

/-!
A unit increment reuses the exact calendar or fixed-duration theory.
For larger increments the signed distance is rounded to a multiple of
the scaled unit before balancing it. The separate month case covers
truncation between first-of-month dates less than a year apart.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Precision
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)

open Rounding (Display Form Difference DifferenceResult form display)

def width (a : Payload) (s : Settings) : Option Int :=
  match a,s.unit with
  | .yearMonth _,.month => if s.mode = .trunc then some 1 else none
  | .yearMonth _,_ => none
  | _,u => Rounding.step u

def compute (since : Bool) (s : Settings) (a b : Payload) : Option Duration := do
  guard (a.family = b.family)
  if s.increment = 1 then return ← Rounding.difference since false s.mode s.unit a b
  let f ← form a.family s.unit false
  let k ← width a s
  guard (0 < k)
  let x ← Exact.coordinate a
  let y ← Exact.coordinate b
  -- The month ordinal suffices for truncation when neither endpoint
  -- has a residual day and no whole year has to be separated first.
  if a.family = .yearMonth then guard ((x-y).natAbs < 12)
  display f (value since s.mode x y (k * s.increment))

inductive Derivation (since : Bool) (s : Settings) (a b : Payload) (d : Duration) : Prop where
  | single : s.increment = 1 → DifferenceResult since false s.mode s.unit a b d →
      Derivation since s a b d
  | multiple {f k x y n} : 1 < s.increment → form a.family s.unit false = some f →
      width a s = some k → 0 < k →
      Exact.coordinate a = some x → Exact.coordinate b = some y →
      (a.family = .yearMonth → (x-y).natAbs < 12) →
      Difference s.mode (if since then x-y else y-x) (k * s.increment) n →
      Display f n d → Derivation since s a b d

theorem Derivation.valid {since s a b d} (h : Derivation since s a b d) : d.valid = true := by
  cases h with
  | single _ h => exact h.valid
  | multiple _ _ _ _ _ _ _ _ h => exact h.valid

private theorem requireIt {p : Prop} [Decidable p] {x : Unit}
    (ok : (guard p : Option Unit) = some x) : p := by
  unfold guard at ok
  split at ok
  · assumption
  · cases ok

private theorem last {a : Payload} {x y : Int} {q : Option Duration} {d}
    (ok : (do
      if a.family = .yearMonth then guard ((x-y).natAbs < 12)
      q) = some d) :
    (a.family = .yearMonth → (x-y).natAbs < 12) ∧ q = some d := by
  by_cases e : a.family = .yearMonth
  · rw [ite_eq_left e] at ok
    obtain ⟨_,good,h⟩ := Exact.next ok
    exact ⟨fun _ => requireIt good,h⟩
  · rw [ite_eq_right e] at ok
    exact ⟨fun z => False.elim (e z),ok⟩

theorem computed {since s a b d}
    (lo : 1 ≤ s.increment)
    (ok : compute since s a b = some d) :
    a.family = b.family ∧ Derivation since s a b d := by
  unfold compute at ok
  obtain ⟨_,families,h⟩ := Exact.next ok
  refine ⟨requireIt families,?_⟩
  by_cases single : s.increment = 1
  · rw [ite_eq_left single] at h
    cases hit : Rounding.difference since false s.mode s.unit a b <;>
      rw [hit] at h <;> cases h
    exact .single single (Rounding.differs hit)
  rw [ite_eq_right single] at h
  obtain ⟨f,chosen,h⟩ := Exact.next h
  obtain ⟨k,w,h⟩ := Exact.next h
  obtain ⟨_,good,h⟩ := Exact.next h
  have pos := requireIt good
  obtain ⟨x,left,h⟩ := Exact.next h
  obtain ⟨y,right,h⟩ := Exact.next h
  obtain ⟨short,shown⟩ := last (a := a) (x := x) (y := y) h
  exact .multiple (Nat.lt_of_le_of_ne lo (Ne.symm single)) chosen w pos left right short
    (direct since s.mode x y (scaled pos lo)) (Rounding.displayed shown)

end JsProof.Objects.Temporal.Precision
